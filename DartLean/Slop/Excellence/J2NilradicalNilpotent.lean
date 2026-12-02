module

public import DartLean.Slop.Excellence.J2NoetherianHelpers
public import DartLean.Slop.Excellence.J2LocalMaximalFG
public import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.RingTheorems.T_101415.Spectrum
public import DartLean.Slop.RingProperties.P_134.Meta
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Noetherian.Nilpotent

@[expose] public section

/-! # The nilradical of a J-2 ring is nilpotent

* `J2Nilpotent.exists_nilradical_pow_le_pow` — if `K ⊆ B` is finitely generated and `B ⧸ K` is
  Noetherian, then some power of `Nil(B)` lies in `⋂ₙ Kⁿ`: the `K`-adic completion is Noetherian
  (Stacks 05GH), so its nilradical is nilpotent, and `⋂ₙ Kⁿ` is the kernel of `B → B̂`.
* `J2Nilpotent.exists_fg_isNoetherianRing_away` — for a prime `P` of a J-2 ring `R` there are a
  finitely generated `K ⊆ P` and `h ∉ P` such that `R_{gh} ⧸ K R_{gh}` is Noetherian for every
  `g`.  `K R_P = P R_P` (the maximal ideal of a local J-2 ring is finitely generated), so `P` is a
  regular point of `R ⧸ K`; J-2 gives a basic open `D(h)` of regular points, and a J-2 ring with
  Noetherian local rings is Noetherian.
* `J2Nilpotent.isNilpotent_nilradical` — **every commutative J-2 ring has nilpotent nilradical.**
  Let `I*` be the largest ideal `I` such that some `N^a` (`N = Nil(R)`) vanishes on `D(I)`
  (it exists because `Spec R` is Noetherian).  If `I* ≠ R`, take a minimal prime `P` of `I*` and
  `g ∉ P` in the other (finitely many) minimal primes.  For `x ∈ N^a` and `k ∈ P`, `gk` is in
  `√Ann(x)`.  With `K`, `h` as above and `B = R_{gh}`, `K B` is finitely generated, so `K^j B`
  kills `x` for some `j`, while `N^e B ⊆ ⋂ₙ Kⁿ B`.  Hence `N^{a+e}` vanishes on `D(I*) ∪ D(gh)`,
  so `gh ∈ I* ⊆ P`, a contradiction.
-/

universe u

namespace DartLean

namespace J2Nilpotent

/-- **Completion bound.**  If `K` is finitely generated and `B ⧸ K` is Noetherian, then some
power of the nilradical of `B` lies in every power of `K`. -/
theorem exists_nilradical_pow_le_pow {B : Type*} [CommRing B] {K : Ideal B} (hK : K.FG)
    [IsNoetherianRing (B ⧸ K)] : ∃ e : ℕ, ∀ u ∈ nilradical B ^ e, ∀ n : ℕ, u ∈ K ^ n := by
  have := Ideal.isNoetherianRing_adicCompletion_of_fg K hK
  obtain ⟨e, he⟩ := IsNoetherianRing.isNilpotent_nilradical (AdicCompletion K B)
  refine ⟨e, fun u hu n => ?_⟩
  have hle : (nilradical B).map (algebraMap B (AdicCompletion K B)) ≤
      nilradical (AdicCompletion K B) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact mem_nilradical.mpr ((mem_nilradical.mp hx).map _)
  have hmem : algebraMap B (AdicCompletion K B) u ∈ nilradical (AdicCompletion K B) ^ e :=
    Ideal.pow_right_mono hle e (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hu)
  rw [he, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
  have h1 : (AdicCompletion.of K B u).val n = 0 := by
    have h0 : AdicCompletion.of K B u = 0 := hmem
    rw [h0]
    rfl
  rw [AdicCompletion.of_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, Ideal.mul_top] at h1
  exact h1

variable {R : Type u} [CommRing R]

/-- If `R_{f̄}` is Noetherian for the image `f̄` of `f` in `R ⧸ K`, then `R_f ⧸ K R_f` is
Noetherian: it is a quotient of `(R ⧸ K)_{f̄}`. -/
theorem isNoetherianRing_away_quotient {K : Ideal R} (f : R)
    (h : IsNoetherianRing (Localization.Away (Ideal.Quotient.mk K f))) :
    IsNoetherianRing (Localization.Away f ⧸ K.map (algebraMap R (Localization.Away f))) := by
  set B := Localization.Away f
  set KB := K.map (algebraMap R B)
  set fb := Ideal.Quotient.mk K f
  let φ0 : R ⧸ K →+* B ⧸ KB := Ideal.Quotient.lift K
    ((Ideal.Quotient.mk KB).comp (algebraMap R B))
    (fun k hk => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hk))
  have hφ0 (r : R) : φ0 (Ideal.Quotient.mk K r) = Ideal.Quotient.mk KB (algebraMap R B r) := rfl
  have hu : ∀ y : Submonoid.powers fb, IsUnit (φ0 y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, hφ0]
    exact ((IsLocalization.Away.algebraMap_isUnit f).map (Ideal.Quotient.mk KB)).pow n
  let φ : Localization.Away fb →+* B ⧸ KB := IsLocalization.lift hu
  refine isNoetherianRing_of_surjective _ _ φ ?_
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨r, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) b
  refine ⟨IsLocalization.mk' (Localization.Away fb) (Ideal.Quotient.mk K r)
    (⟨fb ^ n, n, rfl⟩ : Submonoid.powers fb), ?_⟩
  rw [IsLocalization.lift_mk'_spec]
  change φ0 (Ideal.Quotient.mk K r) = φ0 (Ideal.Quotient.mk K (f ^ n)) * _
  rw [hφ0, hφ0, ← map_mul]
  congr 1
  exact (IsLocalization.mk'_spec' B r _).symm

/-- **Noetherian neighbourhood.**  For a prime `P` of a J-2 ring there are a finitely generated
`K ⊆ P` and `h ∉ P` such that `R_{gh} ⧸ K R_{gh}` is Noetherian for every `g`. -/
theorem exists_fg_isNoetherianRing_away (hJ : IsJ2 R) (P : Ideal R) [P.IsPrime] :
    ∃ K : Ideal R, K.FG ∧ K ≤ P ∧ ∃ h ∉ P, ∀ g : R,
      IsNoetherianRing (Localization.Away (g * h) ⧸
        K.map (algebraMap R (Localization.Away (g * h)))) := by
  let E := Localization.AtPrime P
  have hJE : IsJ2 E := hJ.of_isLocalization P.primeCompl E
  have hfgE : (P.map (algebraMap R E)).FG := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P E]
    exact NotJ2.fg_maximalIdeal_of_isJ2 hJE
  obtain ⟨G, hGfg, hGP, hmap⟩ := J2Noetherian.exists_fg_le_map_eq P P hfgE
  have hkillP : ∀ p ∈ P, ∃ s ∉ P, s * p ∈ G := by
    intro q hq
    have : algebraMap R E q ∈ G.map (algebraMap R E) := hmap (Ideal.mem_map_of_mem _ hq)
    obtain ⟨s, hs, hsq⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl E G q).mp this
    exact ⟨s, hs, hsq⟩
  obtain ⟨h, hhP, hreg⟩ := J2Noetherian.exists_regular_nbhd hJ P G hGP hkillP
  refine ⟨G, hGfg, hGP, h, hhP, fun g => isNoetherianRing_away_quotient _ ?_⟩
  set fb := Ideal.Quotient.mk G (g * h)
  have hJC : IsJ2 (R ⧸ G) := hJ.of_finiteType inferInstance
  have hJD : IsJ2 (Localization.Away fb) := hJC.of_isLocalization (Submonoid.powers fb) _
  refine J2Noetherian.isNoetherianRing_of_isJ2_of_locally hJD (fun Q _ => ?_)
    (fun Q _ => J2Krull.exists_fg_le_radical hJD Q)
  set Q' := Q.comap (algebraMap (R ⧸ G) (Localization.Away fb))
  have hfQ : fb ∉ Q' := fun hf =>
    Ideal.IsPrime.ne_top ‹Q.IsPrime› (Ideal.eq_top_of_isUnit_mem Q hf
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away fb) fb))
  have hhQ : Ideal.Quotient.mk G h ∉ Q' := fun hh =>
    hfQ (by rw [show fb = _ * _ from map_mul _ g h]; exact Q'.mul_mem_left _ hh)
  have hR : IsRegularLocalRing (Localization.AtPrime Q') := hreg ⟨Q', inferInstance⟩ hhQ
  exact isNoetherianRing_of_ringEquiv _
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers fb) Q).toRingEquiv

/-- **Every commutative J-2 ring has nilpotent nilradical.** -/
theorem isNilpotent_nilradical (hJ : IsJ2 R) : IsNilpotent (nilradical R) := by
  classical
  set N := nilradical R
  let A : R → Ideal R := fun x => (Submodule.span R {x}).annihilator
  have hA (x r : R) : r ∈ A x ↔ r * x = 0 := by
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
  -- `I` is good if some `N ^ a` vanishes on `D(I)`.
  let Good : Ideal R → Prop := fun I => ∃ a : ℕ, ∀ x ∈ N ^ a, I ≤ (A x).radical
  have hbot : Good ⊥ := ⟨0, fun _ _ => bot_le⟩
  have hsup : ∀ I J, Good I → Good J → Good (I ⊔ J) := by
    rintro I J ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨max a b, fun x hx => sup_le
      (ha x (Ideal.pow_le_pow_right (le_max_left a b) hx))
      (hb x (Ideal.pow_le_pow_right (le_max_right a b) hx))⟩
  -- The largest good ideal.
  set S : Set (Ideal R) := {I | Good I}
  set I := sSup S
  have hgoodI : Good I := by
    obtain ⟨F, hFfg, hFI, hIF⟩ := J2Krull.exists_fg_le_radical hJ I
    have hdir : DirectedOn (· ≤ ·) S := fun I₁ h₁ I₂ h₂ =>
      ⟨I₁ ⊔ I₂, hsup I₁ I₂ h₁ h₂, le_sup_left, le_sup_right⟩
    obtain ⟨I₀, ⟨a, ha⟩, hFI₀⟩ := (isCompactElement_iff_le_of_directed_sSup_le F).mp
      ((Submodule.fg_iff_compact F).mp hFfg) S ⟨⊥, hbot⟩ hdir hFI
    refine ⟨a, fun x hx => hIF.trans ?_⟩
    calc F.radical ≤ I₀.radical := Ideal.radical_mono hFI₀
      _ ≤ (A x).radical.radical := Ideal.radical_mono (ha x hx)
      _ = (A x).radical := Ideal.radical_idem _
  obtain ⟨a, ha⟩ := hgoodI
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
    have hPp : P.IsPrime := hP.1.1
    -- `g ∉ P` lying in every other minimal prime of `I`.
    set T := (J2Krull.finite_minimalPrimes hJ I).toFinset
    have hmemT : ∀ P', P' ∈ T ↔ P' ∈ I.minimalPrimes := fun _ => Set.Finite.mem_toFinset _
    have hex : ∀ P' ∈ T.erase P, ∃ x ∈ P', x ∉ P := by
      intro P' hP'
      obtain ⟨hne', hP'T⟩ := Finset.mem_erase.mp hP'
      have hP'm := (hmemT P').mp hP'T
      by_contra hall
      push Not at hall
      exact hne' (le_antisymm hall (hP.2 hP'm.1 hall))
    choose! y hyP' hyP using hex
    set g := ∏ P' ∈ T.erase P, y P'
    have hgP : g ∉ P := by
      rw [Ideal.IsPrime.prod_mem_iff]
      push Not
      exact fun P' hP' => hyP P' hP'
    have hgP' : ∀ P' ∈ I.minimalPrimes, P' ≠ P → g ∈ P' := by
      intro P' hP' hne'
      have hmem : P' ∈ T.erase P := Finset.mem_erase.mpr ⟨hne', (hmemT P').mpr hP'⟩
      have hg : g = y P' * ∏ P'' ∈ (T.erase P).erase P', y P'' :=
        (Finset.mul_prod_erase _ _ hmem).symm
      rw [hg]
      exact Ideal.mul_mem_right _ _ (hyP' P' hmem)
    -- `g k ∈ √Ann(x)` for `x ∈ N ^ a` and `k ∈ P`.
    have hgk : ∀ x ∈ N ^ a, ∀ k ∈ P, g * k ∈ (A x).radical := by
      intro x hx k hk
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro Q ⟨hAQ, hQ⟩
      have hIQ : I ≤ Q := (ha x hx).trans (hQ.radical_le_iff.mpr hAQ)
      obtain ⟨P', hP', hP'Q⟩ := Ideal.exists_minimalPrimes_le hIQ
      by_cases hP'P : P' = P
      · exact Q.mul_mem_left g (hP'Q (hP'P ▸ hk))
      · exact Q.mul_mem_right k (hP'Q (hgP' P' hP' hP'P))
    obtain ⟨K, hKfg, hKP, h, hhP, hnoeth⟩ := exists_fg_isNoetherianRing_away hJ P
    set f := g * h
    set B := Localization.Away f
    have := hnoeth g
    obtain ⟨e, he⟩ := exists_nilradical_pow_le_pow (hKfg.map (algebraMap R B))
    have hgu : IsUnit (algebraMap R B g) :=
      isUnit_of_mul_isUnit_left (x := algebraMap R B g) (y := algebraMap R B h)
        (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit f)
    have hker : N ^ (a + e) ≤ RingHom.ker (algebraMap R B) := by
      rw [pow_add]
      refine Ideal.mul_le.mpr fun x hx u hu => ?_
      rw [RingHom.mem_ker, map_mul]
      have hKrad : K.map (algebraMap R B) ≤
          (Submodule.span B {algebraMap R B x}).annihilator.radical := by
        rw [Ideal.map_le_iff_le_comap]
        intro k hk
        obtain ⟨n, hn⟩ := hgk x hx k (hKP hk)
        rw [hA] at hn
        refine ⟨n, ?_⟩
        rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
        have h' := congrArg (algebraMap R B) hn
        rw [map_mul, map_pow, map_mul, mul_pow, map_zero, mul_assoc] at h'
        exact (hgu.pow n).mul_right_eq_zero.mp h'
      obtain ⟨j, hj⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hKrad (hKfg.map _)
      have hu' : algebraMap R B u ∈ nilradical B ^ e := by
        have hle : N.map (algebraMap R B) ≤ nilradical B := by
          rw [Ideal.map_le_iff_le_comap]
          intro z hz
          exact mem_nilradical.mpr ((mem_nilradical.mp hz).map _)
        exact Ideal.pow_right_mono hle e
          (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hu)
      have hmem := hj (he _ hu' j)
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hmem
      rw [mul_comm]
      exact hmem
    have hgood : Good (I ⊔ Ideal.span {f}) := by
      refine ⟨a + e, fun x hx => sup_le (ha x (Ideal.pow_le_pow_right (Nat.le_add_right a e) hx))
        ?_⟩
      rw [Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B x).mp (hker hx)
      exact ⟨n, (hA x _).mpr hm⟩
    have hle : I ⊔ Ideal.span {f} ≤ I := le_sSup (show _ ∈ S from hgood)
    have hfI : f ∈ I := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
    rcases hPp.mem_or_mem (hP.1.2 hfI) with hg | hh
    · exact hgP hg
    · exact hhP hh
  refine ⟨a, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨n, hn⟩ := (ha x hx) (htop ▸ Submodule.mem_top : (1 : R) ∈ I)
  rw [one_pow, hA, one_mul] at hn
  exact (Ideal.mem_bot).mpr hn

end J2Nilpotent

end DartLean
