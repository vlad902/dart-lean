module

public import Mathlib.Combinatorics.Matroid.Init
public import MathlibPRs.PR26218.RingTheory.CohenMacaulay.Basic
public import MathlibPRs.PR38331.RingTheory.AdicCompletion.Noetherian

@[expose] public section

/-! # Cohen–Macaulayness ascends along flat local maps with field closed fibre

`isCohenMacaulayLocalRing_of_flat_of_map_maximalIdeal`: if `A → B` is a flat local homomorphism
of Noetherian local rings with `𝔪_A B = 𝔪_B` and `A` is Cohen–Macaulay, so is `B`.  Take a
maximal `A`-regular sequence `rs ⊆ 𝔪_A` of length `d = dim A` (`depth A = d`); then
`dim A/(rs) = 0`, so `𝔪_B` is the only prime over `(rs)B`, whence `dim B ≤ d` (Krull's height
theorem); and `rs` stays regular in `B` (faithful flatness), so `depth B ≥ d`.

`isCohenMacaulayRing_adicCompletion`: the `I`-adic completion of a Noetherian Cohen–Macaulay ring
is Cohen–Macaulay — same globalization as `isRegularRing_adicCompletion`
(`DartLean/Slop/Completion/RegularCompletionIdeal.lean`). -/

namespace DartLean

universe u

open IsLocalRing RingTheory.Sequence

section Local

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [Module.Flat A B]
  [IsLocalHom (algebraMap A B)]

/-- **A regular system of parameters in a Cohen–Macaulay local ring**: a regular sequence in
`𝔪` of length `dim A`, over which `𝔪` is the only prime. -/
theorem exists_isRegular_sop [IsCohenMacaulayLocalRing A] :
    ∃ rs : List A, IsRegular A rs ∧ (∀ r ∈ rs, r ∈ maximalIdeal A) ∧
      (rs.length : WithBot ℕ∞) = ringKrullDim A ∧
      ∀ p : Ideal A, p.IsPrime → Ideal.ofList rs ≤ p → p = maximalIdeal A := by
  -- a maximal regular sequence of `A`
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = d := by
    have := ringKrullDim_lt_top (R := A)
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := A))
    have hnt : n ≠ ⊤ := by
      rintro rfl; rw [← hn] at this; exact absurd this (by simp)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
    exact ⟨m, by rw [← hn, ← hm]; rfl⟩
  have deptheq : IsLocalRing.depth (ModuleCat.of A A) = d := by
    rw [← WithBot.coe_inj, ← (isCohenMacaulayLocalRing_def A).mp ‹_›, hd]
    rfl
  rw [IsLocalRing.depth_eq_sSup_length_isRegular] at deptheq
  obtain ⟨rs, reg, mem, len⟩ := Set.mem_of_eq_of_mem deptheq.symm
    (@ENat.sSup_mem_of_nonempty_of_lt_top _ (by use 0, []; simpa using IsRegular.nil _ _)
      (lt_of_eq_of_lt deptheq (ENat.natCast_lt_top d)))
  have len' : rs.length = d := Nat.cast_inj.mp len
  have hdim0 : ringKrullDim (A ⧸ Ideal.ofList rs) = 0 := by
    rw [← ENat.WithBot.add_natCast_cancel (c := rs.length), zero_add,
      ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs reg, len', hd]
  -- every prime over `(rs)` is `𝔪_A`
  have hprimeA : ∀ p : Ideal A, p.IsPrime → Ideal.ofList rs ≤ p → p = maximalIdeal A := by
    intro p hp hle
    have : Nontrivial (A ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top hp.ne_top hle)
    have : Ring.KrullDimLE 0 (A ⧸ Ideal.ofList rs) := by
      rw [Ring.krullDimLE_iff, hdim0]; rfl
    have hq : (p.map (Ideal.Quotient.mk (Ideal.ofList rs))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hle)
    have hmax := hq.isMaximal'
    have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.ofList rs))
      (K := p.map (Ideal.Quotient.mk (Ideal.ofList rs))) Ideal.Quotient.mk_surjective
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hle] at this
    exact IsLocalRing.eq_maximalIdeal this
  exact ⟨rs, reg, mem, by rw [len', hd], hprimeA⟩

/-- The dimension/depth estimate behind `isCohenMacaulayLocalRing_of_flat_of_map_maximalIdeal`:
`dim B ≤ dim A ≤ depth B`. -/
theorem ringKrullDim_le_and_le_depth_of_flat [IsCohenMacaulayLocalRing A]
    (hmap : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    ringKrullDim B ≤ ringKrullDim A ∧
      ringKrullDim A ≤ IsLocalRing.depth (ModuleCat.of B B) := by
  obtain ⟨rs, reg, mem, hlen, hprimeA⟩ := exists_isRegular_sop A
  -- transport to `B`
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let rs' := rs.map (algebraMap A B)
  have reg' : IsRegular B rs' := reg.of_faithfullyFlat
  have mem' : ∀ r ∈ rs', r ∈ maximalIdeal B := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact hmap ▸ Ideal.mem_map_of_mem _ (mem a ha)
  -- `𝔪_B` is minimal over `(rs')`
  have hminB : maximalIdeal B ∈ (Ideal.ofList rs').minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr mem'⟩, fun q ⟨hq, hle⟩ _ => ?_⟩
    have hqA : q.comap (algebraMap A B) = maximalIdeal A := by
      refine hprimeA _ (Ideal.comap_isPrime _ _) (Ideal.span_le.mpr fun a ha => ?_)
      exact hle (Ideal.subset_span (List.mem_map_of_mem ha))
    rw [← hmap, Ideal.map_le_iff_le_comap, hqA]
  have hdimB : ringKrullDim B ≤ rs.length := by
    classical
    rw [← maximalIdeal_height_eq_ringKrullDim]
    have hspan : Ideal.ofList rs' = Ideal.span (rs'.toFinset : Set B) := by
      simp [Ideal.ofList]
    rw [hspan] at hminB
    have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hminB
    have hc : rs'.toFinset.card ≤ rs.length := (List.toFinset_card_le _).trans (by simp [rs'])
    exact_mod_cast h.trans (by exact_mod_cast hc)
  rw [← hlen]
  refine ⟨hdimB, ?_⟩
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  have : (rs.length : ℕ∞) ≤ sSup {(List.length rs : ℕ∞) | (rs : List B)
      (_ : RingTheory.Sequence.IsRegular (ModuleCat.of B B) rs)
      (_ : ∀ r ∈ rs, r ∈ maximalIdeal B)} :=
    le_sSup ⟨rs', reg', mem', by simp [rs']⟩
  exact_mod_cast this

theorem isCohenMacaulayLocalRing_of_flat_of_map_maximalIdeal [IsCohenMacaulayLocalRing A]
    (hmap : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    IsCohenMacaulayLocalRing B :=
  have h := ringKrullDim_le_and_le_depth_of_flat A B hmap
  isCohenMacaulayLocalRing_of_ringKrullDim_le_depth B (h.1.trans h.2)

end Local

/-- **Completing a Noetherian Cohen–Macaulay ring at any ideal gives a Cohen–Macaulay ring.**
Every maximal `M` of `R̂ = R̂_I` is `𝔠 R̂` for the maximal ideal `𝔠 = M ∩ R ⊇ I`, so
`R_𝔠 → R̂_M` is flat local with `𝔪 R̂_M = 𝔪_{R̂_M}`, and
`isCohenMacaulayLocalRing_of_flat_of_map_maximalIdeal` applies. -/
theorem isCohenMacaulayRing_adicCompletion {R : Type u} [CommRing R] [IsNoetherianRing R]
    [hCM : IsCohenMacaulayRing R] (I : Ideal R) : IsCohenMacaulayRing (AdicCompletion I R) := by
  let S := AdicCompletion I R
  have hfg : I.FG := Ideal.fg_of_isNoetherianRing I
  let J : Ideal S := I.map (algebraMap R S)
  have : IsAdicComplete J S := AdicCompletion.isAdicComplete_self I hfg
  rw [isCohenMacaulayRing_iff]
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
  have : IsCohenMacaulayLocalRing (Localization.AtPrime 𝔠) := hCM.CM_localize 𝔠 h𝔠p
  exact isCohenMacaulayLocalRing_of_flat_of_map_maximalIdeal _ _ hmap

end DartLean
