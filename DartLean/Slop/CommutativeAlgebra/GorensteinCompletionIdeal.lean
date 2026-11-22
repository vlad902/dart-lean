module

public import DartLean.Slop.CommutativeAlgebra.CohenMacaulayCompletionIdeal
public import MathlibPRs.PR32035.RingTheory.Gorenstein.Localization
public import MathlibPRs.PR33379.RingTheory.Gorenstein.CohenMacaulay

@[expose] public section

/-! # Gorensteinness ascends along flat local maps with trivial closed fibre

`isGorensteinLocalRing_of_flat_of_map_maximalIdeal`: let `A → B` be a flat local homomorphism
of Noetherian local rings with `𝔪_A B = 𝔪_B` and surjective residue map.  If `A` is Gorenstein,
so is `B`.  Take a regular system of parameters `rs` of the Cohen–Macaulay ring `A`
(`exists_isRegular_sop`), `J = (rs)`.  Then `𝔪_A^k ⊆ J`, and `A ⧸ J → B ⧸ J B` is an
isomorphism: injective by faithful flatness, surjective because `B = A + 𝔪_A^n B` for all `n`.
Gorensteinness passes down and up regular sequences
(`quotient_regular_isGorenstein_iff_isGorenstein`), and `rs` stays regular in `B`.

`isGorensteinRing_adicCompletion`: the `I`-adic completion of a Noetherian Gorenstein ring is
Gorenstein (globalization as in `isCohenMacaulayRing_adicCompletion`). -/

namespace DartLean

universe u

open IsLocalRing RingTheory.Sequence

section Local

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [Module.Flat A B]
  [IsLocalHom (algebraMap A B)]

omit [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] [IsLocalHom (algebraMap A B)] in
/-- `B = A + 𝔪_A^n B`, with the `A`-part chosen in `𝔪_A^n`-steps. -/
theorem exists_sub_mem_map_pow [IsLocalRing A]
    (hmap : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) (n : ℕ) (b : B) :
    ∃ a : A, b - algebraMap A B a ∈ ((maximalIdeal A) ^ n).map (algebraMap A B) := by
  -- one step: `𝔪^n B ⊆ A-image of 𝔪^n + 𝔪^{n+1} B`
  have step : ∀ (n : ℕ), ∀ d ∈ ((maximalIdeal A) ^ n).map (algebraMap A B),
      ∃ a ∈ (maximalIdeal A) ^ n,
        d - algebraMap A B a ∈ ((maximalIdeal A) ^ (n + 1)).map (algebraMap A B) := by
    intro n d hd
    refine Submodule.span_induction (p := fun d _ => ∃ a ∈ (maximalIdeal A) ^ n,
        d - algebraMap A B a ∈ ((maximalIdeal A) ^ (n + 1)).map (algebraMap A B)) ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · exact ⟨0, Ideal.zero_mem _, by simp⟩
    · rintro x y _ _ ⟨a, ha, hx⟩ ⟨a', ha', hy⟩
      refine ⟨a + a', Ideal.add_mem _ ha ha', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy
    · rintro c x _ ⟨a, ha, hx⟩
      obtain ⟨ac, hc⟩ := hres c
      refine ⟨ac * a, Ideal.mul_mem_left _ _ ha, ?_⟩
      have h1 : (c - algebraMap A B ac) * algebraMap A B a ∈
          ((maximalIdeal A) ^ (n + 1)).map (algebraMap A B) := by
        rw [pow_succ', Ideal.map_mul, hmap]
        exact Ideal.mul_mem_mul hc (Ideal.mem_map_of_mem _ ha)
      have h2 : c * (x - algebraMap A B a) ∈
          ((maximalIdeal A) ^ (n + 1)).map (algebraMap A B) := Ideal.mul_mem_left _ _ hx
      have := Ideal.add_mem _ h1 h2
      rw [smul_eq_mul, map_mul]
      convert this using 1
      ring
  induction n with
  | zero => exact ⟨0, by simp [Ideal.map_top]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨a', _, ha'⟩ := step n _ ha
    exact ⟨a + a', by rw [map_add, ← sub_sub]; exact ha'⟩

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- For an ideal `J ⊇ 𝔪_A^k`, `A ⧸ J ≅ B ⧸ J B`. -/
theorem quotientMap_bijective [IsLocalRing A]
    (hmap : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) (J : Ideal A) (k : ℕ)
    (hk : (maximalIdeal A) ^ k ≤ J) :
    Function.Bijective (Ideal.quotientMap (J.map (algebraMap A B)) (algebraMap A B)
      Ideal.le_comap_map) := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨Ideal.quotientMap_injective' (Ideal.comap_map_eq_self_of_faithfullyFlat J).le, ?_⟩
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := exists_sub_mem_map_pow A B hmap hres k b
  refine ⟨Ideal.Quotient.mk J a, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
  have := Ideal.map_mono (f := algebraMap A B) hk ha
  rw [← neg_mem_iff, neg_sub] at this
  exact this

theorem isGorensteinLocalRing_of_flat_of_map_maximalIdeal [IsGorensteinLocalRing A]
    (hmap : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) :
    IsGorensteinLocalRing B := by
  have : IsCohenMacaulayLocalRing A := isCohenMacaulayLocalRing_of_isGorensteinLocalRing A
  obtain ⟨rs, reg, mem, -, hprimeA⟩ := exists_isRegular_sop A
  set J := Ideal.ofList rs
  -- `𝔪^k ⊆ J`
  have hrad : maximalIdeal A ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨hle, hp⟩ => (hprimeA p hp hle).ge
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (Ideal.fg_of_isNoetherianRing _)
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let rs' := rs.map (algebraMap A B)
  have reg' : IsRegular B rs' := reg.of_faithfullyFlat
  have hJ' : J.map (algebraMap A B) = Ideal.ofList rs' := by
    simp only [J, Ideal.ofList, Ideal.map_span, rs']
    congr 1
    ext x
    simp
  let e : A ⧸ J ≃+* B ⧸ Ideal.ofList rs' :=
    (RingEquiv.ofBijective _ (quotientMap_bijective A B hmap hres J k hk)).trans
      (Ideal.quotEquivOfEq hJ')
  have : IsGorensteinLocalRing (A ⧸ J) :=
    (quotient_regular_isGorenstein_iff_isGorenstein A rs reg).mp ‹_›
  have : IsGorensteinLocalRing (B ⧸ Ideal.ofList rs') := IsGorensteinLocalRing.of_ringEquiv e
  exact (quotient_regular_isGorenstein_iff_isGorenstein B rs' reg').mpr this

end Local

/-- **Completing a Noetherian Gorenstein ring at any ideal gives a Gorenstein ring.**  As in
`isCohenMacaulayRing_adicCompletion`, every `R_𝔠 → (R̂_I)_M` is flat local with
`𝔠 (R̂_I)_M` maximal; its residue map is surjective because `R ⧸ I ↠ R̂_I ⧸ I R̂_I`. -/
theorem isGorensteinRing_adicCompletion {R : Type u} [CommRing R] [IsNoetherianRing R]
    [hG : IsGorensteinRing R] (I : Ideal R) : IsGorensteinRing (AdicCompletion I R) := by
  let S := AdicCompletion I R
  have hfg : I.FG := Ideal.fg_of_isNoetherianRing I
  let J : Ideal S := I.map (algebraMap R S)
  have : IsAdicComplete J S := AdicCompletion.isAdicComplete_self I hfg
  rw [isGorensteinRing_iff]
  intro M hM
  set 𝔠 : Ideal R := M.comap (algebraMap R S) with h𝔠
  let f : S →+* R ⧸ I := (AdicCompletion.evalOneₐ I).toRingHom
  have hf : Function.Surjective f := AdicCompletion.evalOneₐ_surjective I
  have hker : RingHom.ker f = J := AdicCompletion.ker_evalOneₐ_eq_map I hfg
  have hJM : J ≤ M := (IsAdicComplete.le_jacobson J).trans
    (Ideal.jacobson_bot (R := S) ▸ Ring.jacobson_le_of_isMaximal (R := S) M) |>.trans le_rfl
  have hM' : (M.map f).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hf (hker ▸ hJM)
  have h𝔠eq : 𝔠 = (M.map f).comap (Ideal.Quotient.mk I) := by
    rw [h𝔠, ← AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk, ← Ideal.comap_comap]
    congr 1
    rw [Ideal.comap_map_of_surjective' f hf, hker, sup_eq_left.mpr hJM]
  have h𝔠max : 𝔠.IsMaximal := by
    rw [h𝔠eq]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hI𝔠 : I ≤ 𝔠 := fun x hx => hJM (Ideal.mem_map_of_mem _ hx)
  have h𝔠S : 𝔠.map (algebraMap R S) = M :=
    (AdicCompletion.isMaximal_map_of_le I 𝔠 hI𝔠 hfg).eq_of_le hM.ne_top Ideal.map_comap_le
  have hmax : 𝔠.map (algebraMap R (Localization.AtPrime M)) =
      maximalIdeal (Localization.AtPrime M) := by
    rw [IsScalarTower.algebraMap_eq R S (Localization.AtPrime M), ← Ideal.map_map, h𝔠S,
      Localization.AtPrime.map_eq_maximalIdeal]
  have h𝔠p : 𝔠.IsPrime := h𝔠max.isPrime
  have hlo : M.LiesOver 𝔠 := ⟨rfl⟩
  let : Algebra (Localization.AtPrime 𝔠) (Localization.AtPrime M) :=
    Localization.AtPrime.algebraOfLiesOver 𝔠 M
  have halg : algebraMap (Localization.AtPrime 𝔠) (Localization.AtPrime M) =
      Localization.localRingHom 𝔠 M (algebraMap R S) Ideal.LiesOver.over :=
    Localization.AtPrime.algebraMap_eq 𝔠 M
  have hlocal : IsLocalHom (algebraMap (Localization.AtPrime 𝔠) (Localization.AtPrime M)) := by
    rw [halg]
    exact Localization.isLocalHom_localRingHom 𝔠 M (algebraMap R S) Ideal.LiesOver.over
  have hmap : (maximalIdeal (Localization.AtPrime 𝔠)).map
      (algebraMap (Localization.AtPrime 𝔠) (Localization.AtPrime M)) =
      maximalIdeal (Localization.AtPrime M) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, hmax]
  have hres : ∀ b : Localization.AtPrime M, ∃ a : Localization.AtPrime 𝔠,
      b - algebraMap _ _ a ∈ maximalIdeal (Localization.AtPrime M) := by
    intro b
    obtain ⟨s, hs⟩ := M.algebraMap_residueField_surjective (IsLocalRing.residue _ b)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f s)
    have hsr : s - algebraMap R S r ∈ M := by
      apply hJM
      rw [← hker, RingHom.mem_ker, map_sub, ← hr, sub_eq_zero]
      exact (RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk I) r).symm
    refine ⟨algebraMap R _ r, ?_⟩
    have h1 : b - algebraMap S (Localization.AtPrime M) s ∈
        maximalIdeal (Localization.AtPrime M) := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, ← hs]
      rfl
    have h2 : algebraMap S (Localization.AtPrime M) (s - algebraMap R S r) ∈
        maximalIdeal (Localization.AtPrime M) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hsr
    have := Ideal.add_mem _ h1 h2
    rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime 𝔠) (Localization.AtPrime M),
      IsScalarTower.algebraMap_apply R S (Localization.AtPrime M)]
    convert this using 1
    rw [map_sub]
    ring
  have : IsGorensteinLocalRing (Localization.AtPrime 𝔠) := hG.isGorenstein_localize 𝔠 h𝔠p
  exact isGorensteinLocalRing_of_flat_of_map_maximalIdeal _ _ hmap hres

end DartLean
