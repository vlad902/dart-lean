module

public import DartLean.Slop.RingProperties.P_130.KrullLocalization
public import DartLean.Slop.Excellence.J2LocalMaximalFG
public import DartLean.Slop.RingTheorems.T_101415
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.LocalRing.SystemOfParameters
public import TauCeti.RingTheory.KrullDimension.Quotient
public import DartLean.Slop.Excellence.J2NilradicalNilpotent
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import TauCeti.RingTheory.KrullDimension.Module
public import TauCeti.RingTheory.KrullDimension.Regular
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.Order.SuccPred.WithBot
public import Mathlib.Order.SuccPred.ENat

@[expose] public section

/-! # Formal curves in the completion -/

section

/-! ## Dimension of maximal-adic completions of local Krull domains

An element generating an ideal with maximal radical in the completion can be approximated
by an element of the base. Finite-level comparison and Nakayama preserve maximal radical.
In a Krull domain a nonzero nonunit belongs to a height-one prime, so this is impossible
when the maximal ideal is nonzero and has height greater than one.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- A principal parameter of a maximal-adic completion lifts to a principal parameter of the
base when the base maximal ideal is finitely generated. -/
private theorem exists_pow_le_span_of_completion
    (hfg : (maximalIdeal A).FG) :
    let C := AdicCompletion (maximalIdeal A) A
    haveI : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hfg
    (∃ t ∈ maximalIdeal C, ∃ n : ℕ, maximalIdeal C ^ n ≤ Ideal.span {t}) →
      ∃ r ∈ maximalIdeal A, ∃ n : ℕ, maximalIdeal A ^ n ≤ Ideal.span {r} := by
  let m := maximalIdeal A
  let C := AdicCompletion m A
  let : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hfg
  change (∃ t ∈ maximalIdeal C, ∃ n : ℕ, maximalIdeal C ^ n ≤ Ideal.span {t}) → _
  rintro ⟨t, htm, n, htn⟩
  let f := algebraMap A C
  have hmap : maximalIdeal C = m.map f :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl hfg
  let π := AdicCompletion.evalₐ m (n + 1)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (π t)
  have hsub : t - f r ∈ (maximalIdeal C) ^ (n + 1) := by
    rw [hmap, ← Ideal.map_pow, ← AdicCompletion.ker_evalₐ_eq_map_pow hfg, RingHom.mem_ker]
    change π (t - f r) = 0
    rw [map_sub]
    have he : π (f r) = Ideal.Quotient.mk (m ^ (n + 1)) r := AdicCompletion.evalₐ_of m (n + 1) r
    rw [he, hr, sub_self]
  have hrm : r ∈ m := by
    have hfr : f r ∈ maximalIdeal C := by
      have h := Ideal.pow_le_pow_right (I := maximalIdeal C) (show 1 ≤ n + 1 by omega) hsub
      rw [pow_one] at h
      simpa only [sub_sub_cancel] using (maximalIdeal C).sub_mem htm h
    rw [hmap] at hfr
    have hr : r ∈ m ^ 1 := (AdicCompletion.algebraMap_mem_map_pow_iff 1).mp
      (by simpa only [pow_one] using hfr)
    simpa only [pow_one] using hr
  have htspan : Ideal.span {t} ≤ Ideal.span {f r} ⊔ maximalIdeal C ^ (n + 1) := by
    rw [Ideal.span_singleton_le_iff_mem]
    have h := (Ideal.span {f r} ⊔ maximalIdeal C ^ (n + 1)).add_mem
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (f r))) (Ideal.mem_sup_right hsub)
    simpa only [add_sub_cancel] using h
  have hnp : m ^ n ≤ Ideal.span {r} ⊔ m ^ (n + 1) := by
    have h := htn.trans htspan
    rw [hmap, ← Ideal.map_pow, ← Ideal.map_pow,
      ← Set.image_singleton (f := f) (a := r), ← Ideal.map_span,
      ← Ideal.map_sup] at h
    exact Ideal.le_comap_map.trans <| (Ideal.comap_mono h).trans <|
      (Ideal.comap_map_algebraMap_adicCompletion_le (I := m)
        (Ideal.span {r} ⊔ m ^ (n + 1))).trans <| by
        simpa only [sup_assoc, sup_idem] using
          (iInf_le (fun k : ℕ => Ideal.span {r} ⊔ m ^ (n + 1) ⊔ m ^ k) (n + 1))
  refine ⟨r, hrm, n, Submodule.le_of_le_smul_of_le_jacobson (I := m) (hfg.pow (n := n)) ?_ ?_⟩
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  · rwa [Ideal.smul_eq_mul, ← pow_succ']

/-- The completion has dimension greater than one whenever the maximal ideal of the local
Krull domain is nonzero and is not of height one. -/
theorem one_lt_completion_dim [IsDomain A]
    (hKrull : IsKrullDomainPred A) (hfg : (maximalIdeal A).FG)
    (h0 : maximalIdeal A ≠ ⊥) (h1 : (maximalIdeal A).height ≠ 1) :
    1 < ringKrullDim (AdicCompletion (maximalIdeal A) A) := by
  let C := AdicCompletion (maximalIdeal A) A
  let : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hfg
  let : IsNoetherianRing C := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hfg
  by_contra! h
  obtain ⟨xs, hxs⟩ := TauCeti.exists_isSystemOfParameters C
  have hlen : xs.length ≤ 1 := by
    rw [← hxs.length_eq] at h
    exact_mod_cast h
  obtain ⟨n, hn⟩ := hxs.exists_pow_le
  have hparam : ∃ t ∈ maximalIdeal C, ∃ n : ℕ, maximalIdeal C ^ n ≤ Ideal.span {t} := by
    cases xs with
    | nil => exact ⟨0, zero_mem _, n, by simpa [Ideal.ofList] using hn⟩
    | cons t ts =>
      have hnil : ts = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst ts
      exact ⟨t, hxs.mem_maximalIdeal (by simp), n, by simpa [Ideal.ofList] using hn⟩
  obtain ⟨r, hrm, k, hk⟩ := exists_pow_le_span_of_completion hfg hparam
  have hr0 : r ≠ 0 := by
    intro hr
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hzero := hk (Ideal.pow_mem_pow hx k)
    rw [hr, Ideal.span_singleton_zero, Ideal.mem_bot] at hzero
    exact (pow_ne_zero k hx0) hzero
  obtain ⟨P, hP, hheight, hpr⟩ := KrullLoc.exists_height_one_mem hKrull hr0
    ((mem_maximalIdeal r).mp hrm)
  have hmP : maximalIdeal A ≤ P := fun x hx =>
    hP.mem_of_pow_mem k ((Ideal.span_singleton_le_iff_mem P).mpr hpr (hk (Ideal.pow_mem_pow hx k)))
  exact h1 ((le_antisymm hmP (le_maximalIdeal hP.ne_top)).symm ▸ hheight)

/-- A Noetherian local ring has an irreducible component of full dimension. -/
private theorem exists_minimalPrime_full_dim {C : Type*} [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] :
    ∃ Q ∈ minimalPrimes C, ringKrullDim (C ⧸ Q) = ringKrullDim C := by
  obtain ⟨Q, hQ, hQm, hheight⟩ :=
    Ideal.exists_mem_minimalPrimes_height_map_quotientMk_eq (maximalIdeal C)
  let : Q.IsPrime := hQ.isPrime
  let : IsLocalRing (C ⧸ Q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
  have hm : (maximalIdeal C).map (Ideal.Quotient.mk Q) = maximalIdeal (C ⧸ Q) := by
    refine eq_maximalIdeal ?_
    apply (Ideal.map_eq_top_or_isMaximal_of_surjective (f := Ideal.Quotient.mk Q)
      Ideal.Quotient.mk_surjective (maximalIdeal.isMaximal C)).resolve_left
    intro ht
    have h := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk Q)
      Ideal.Quotient.mk_surjective (maximalIdeal C)
    rw [ht, Ideal.comap_top, Ideal.mk_ker, sup_eq_left.mpr hQm] at h
    exact (maximalIdeal.isMaximal C).ne_top h.symm
  rw [hm] at hheight
  refine ⟨Q, hQ, ?_⟩
  simpa only [maximalIdeal_height_eq_ringKrullDim] using
    congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞)) hheight

/-- A prime of the completion of full quotient dimension can be chosen with minimal
contraction among the primes of full quotient dimension. Its contraction contains an ideal
vanishing on completion and misses some element of the maximal ideal. -/
theorem exists_minimal_contraction_of_full_dim (hfg : (maximalIdeal A).FG)
    (hdim : 1 < ringKrullDim (AdicCompletion (maximalIdeal A) A))
    {J : Ideal A} (hJ : J ≤ ⨅ n : ℕ, maximalIdeal A ^ n) :
    let C := AdicCompletion (maximalIdeal A) A
    ∃ Q ∈ minimalPrimes C, ringKrullDim (C ⧸ Q) = ringKrullDim C ∧
      J ≤ Q.comap (algebraMap A C) ∧ Q.comap (algebraMap A C) < maximalIdeal A ∧
      ∀ Q' ∈ minimalPrimes C, ringKrullDim (C ⧸ Q') = ringKrullDim C →
        Q'.comap (algebraMap A C) ≤ Q.comap (algebraMap A C) →
          Q'.comap (algebraMap A C) = Q.comap (algebraMap A C) := by
  let C := AdicCompletion (maximalIdeal A) A
  let : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hfg
  let : IsNoetherianRing C := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hfg
  let f := algebraMap A C
  let S : Set (Ideal C) := {Q | Q ∈ minimalPrimes C ∧ ringKrullDim (C ⧸ Q) = ringKrullDim C}
  have hS : S.Finite := (minimalPrimes.finite_of_isNoetherianRing C).subset fun _ h => h.1
  obtain ⟨Q, hQ, hQdim⟩ := exists_minimalPrime_full_dim (C := C)
  obtain ⟨P, hP⟩ := hS.exists_minimalFor (fun P => P.comap f) S ⟨Q, hQ, hQdim⟩
  let : P.IsPrime := hP.1.1.isPrime
  refine ⟨P, hP.1.1, hP.1.2, ?_, ?_, fun P' hP' hp'd hle => le_antisymm hle (hP.2 ⟨hP', hp'd⟩ hle)⟩
  · intro x hx
    have hx0 : f x = 0 := by
      change AdicCompletion.of (maximalIdeal A) A x = 0
      rw [← LinearMap.mem_ker, AdicCompletion.ker_of]
      rw [Submodule.mem_iInf]
      intro n
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using (hJ.trans (iInf_le _ n)) hx
    change f x ∈ P
    rw [hx0]
    exact P.zero_mem
  · refine lt_of_le_of_ne (le_maximalIdeal ((Ideal.IsPrime.comap f).ne_top)) fun h => ?_
    have hPm : maximalIdeal C ≤ P := by
      rw [TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl hfg]
      exact Ideal.map_le_iff_le_comap.mpr h.ge
    have he : P = maximalIdeal C := le_antisymm (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hPm
    have hdimP : ringKrullDim (C ⧸ P) = 0 := by
      rw [he]
      let : Field (C ⧸ maximalIdeal C) := Ideal.Quotient.field _
      exact ringKrullDim_eq_zero_of_field _
    have hdim0 : ringKrullDim C = 0 := hP.1.2.symm.trans hdimP
    exact (not_lt_of_ge (show (0 : WithBot ℕ∞) ≤ 1 by decide)) (hdim0 ▸ hdim)

omit [IsLocalRing A] in
/-- Among finitely many ideals, a prime minimal under inclusion can be distinguished from
every other ideal by one product of witnesses. -/
theorem exists_distinguishing_element (P : Ideal A) [P.IsPrime]
    {S : Set (Ideal A)} (hS : S.Finite)
    (hmin : ∀ Q ∈ S, Q ≤ P → Q = P) :
    ∃ s ∉ P, ∀ Q ∈ S, Q ≠ P → s ∈ Q := by
  classical
  let T := hS.toFinset.erase P
  have he (Q : T) : ∃ t ∈ (Q : Ideal A), t ∉ P := by
    have hh := Finset.mem_erase.mp Q.property
    apply Set.not_subset.mp
    exact fun h => hh.1 (hmin Q ((Set.Finite.mem_toFinset hS).mp hh.2) h)
  choose t ht htP using he
  refine ⟨∏ Q, t Q, Submonoid.prod_mem P.primeCompl (fun Q _ => htP Q), ?_⟩
  intro Q hQ hne
  let q : T := ⟨Q, Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset hS).mpr hQ⟩⟩
  have hdvd := Finset.dvd_prod_of_mem t (Finset.mem_univ q)
  exact Q.mem_of_dvd hdvd (ht q)

/-- If an ideal is contained in each minimal prime of a finite collection, one power of it
vanishes on localization at every prime in that collection. -/
theorem exists_pow_map_eq_bot_at_minimalPrimes {C : Type*} [CommRing C] [IsNoetherianRing C]
    (H : Ideal C) {S : Set (Ideal C)} (hS : S ⊆ minimalPrimes C)
    (hH : ∀ Q ∈ S, H ≤ Q) :
    ∃ n : ℕ, ∀ Q ∈ S, ∀ _ : Q.IsPrime,
      (H ^ n).map (algebraMap C (Localization.AtPrime Q)) = ⊥ := by
  classical
  let : Fintype S := ((minimalPrimes.finite_of_isNoetherianRing C).subset hS).fintype
  let instancePrime (Q : S) : Q.val.IsPrime := (hS Q.property).isPrime
  have hex (Q : S) :
      letI := instancePrime Q
      ∃ n : ℕ, (H ^ n).map (algebraMap C (Localization.AtPrime Q.val)) = ⊥ := by
    let := instancePrime Q
    let V := Localization.AtPrime Q.val
    let : IsNoetherianRing V := IsLocalization.isNoetherianRing Q.val.primeCompl V inferInstance
    have hdim : Ring.KrullDimLE 0 V := Ring.krullDimLE_iff.mpr (by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q.val V,
        Ideal.height_eq_zero_iff.mpr (hS Q.property)]
      rfl)
    obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical V
    rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal, Ideal.zero_eq_bot] at hn
    refine ⟨n, eq_bot_iff.mpr ?_⟩
    rw [Ideal.map_pow, ← hn]
    exact Ideal.pow_right_mono (by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q.val V]
      exact Ideal.map_mono (hH Q.val Q.property)) n
  choose e he using hex
  refine ⟨Finset.univ.sup e, fun Q hQ _ => eq_bot_iff.mpr ?_⟩
  let q : S := ⟨Q, hQ⟩
  have hle : e q ≤ Finset.univ.sup e := Finset.le_sup (Finset.mem_univ q)
  rw [← he q]
  exact Ideal.map_mono (Ideal.pow_le_pow_right hle)

omit [IsLocalRing A] in
/-- Completion after localization at a nonzero prime that is not of height one again
has dimension greater than one. -/
theorem one_lt_atPrime_completion_dim [IsDomain A] [IsIntegrallyClosed A] (hJ : IsJ2 A)
    (P : Ideal A) [P.IsPrime] (hP0 : P ≠ ⊥) (hP1 : P.height ≠ 1) :
    let B := Localization.AtPrime P
    1 < ringKrullDim (AdicCompletion (maximalIdeal B) B) := by
  let B := Localization.AtPrime P
  let : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_isLocalization B P.primeCompl P.primeCompl_le_nonZeroDivisors
  have hJB : IsJ2 B := hJ.of_isLocalization P.primeCompl B
  have hheight : (maximalIdeal B).height = P.height := by
    apply WithBot.coe_injective
    rw [maximalIdeal_height_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height P B]
  apply one_lt_completion_dim (J2Krull.isKrullDomainPred hJB) (NotJ2.fg_maximalIdeal_of_isJ2 hJB)
  · intro h
    exact hP0 (Ideal.height_eq_zero_iff_eq_bot.mp
      (hheight.symm.trans (Ideal.height_eq_zero_iff_eq_bot.mpr h)))
  · rwa [hheight]

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Finite generation of the normal cone on a basic open

The J-2 Noetherian neighbourhood of a prime supplies a finitely generated ideal inside
the prime. The quotient on that neighbourhood is Noetherian, so the extended prime
is finitely generated there. The associated graded algebra is generated by its
degree-one classes over the quotient by the extended prime.
-/

namespace DartLean.J2JapaneseSemiNoetherian

universe u

variable {A : Type u} [CommRing A]

/-- Around a prime of a J-2 ring, the extended prime is finitely generated on one basic open.
The quotient by the extended prime is Noetherian, and all smaller basic opens in this
neighbourhood retain these properties. -/
theorem exists_fg_prime_away (hJ : IsJ2 A) (P : Ideal A) [P.IsPrime] :
    ∃ h ∉ P, ∀ g : A,
      let B := Localization.Away (g * h)
      let Q := P.map (algebraMap A B)
      Q.FG ∧ IsNoetherianRing (B ⧸ Q) := by
  obtain ⟨K, hKfg, hKP, h, hhP, hN⟩ := J2Nilpotent.exists_fg_isNoetherianRing_away hJ P
  refine ⟨h, hhP, fun g => ?_⟩
  let B := Localization.Away (g * h)
  let f := algebraMap A B
  let I := K.map f
  let Q := P.map f
  have hIQ : I ≤ Q := Ideal.map_mono hKP
  let : IsNoetherianRing (B ⧸ I) := hN g
  have hNoeth : IsNoetherianRing (B ⧸ Q) :=
    isNoetherianRing_of_surjective _ _ (Ideal.Quotient.factor hIQ)
      (Ideal.Quotient.factor_surjective hIQ)
  let l := I.mkQ
  have hmap : (Q.map (Ideal.Quotient.mk I)).FG := IsNoetherian.noetherian _
  have hmap' : (Submodule.map l Q).FG := by
    have he : Submodule.map l Q = (Q.map (Ideal.Quotient.mk I)).restrictScalars B := by
      ext x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      change I.mkQ q ∈ Submodule.map l Q ↔ Ideal.Quotient.mk I q ∈ Q.map (Ideal.Quotient.mk I)
      simp only [Submodule.mem_map, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      rfl
    rw [he]
    exact Submodule.FG.restrictScalars (R := B)
      (S := (Q.map (Ideal.Quotient.mk I) : Submodule (B ⧸ I) (B ⧸ I))) hmap
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker l hmap' ?_, hNoeth⟩
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hIQ]
  exact hKfg.map f

/-- On the same open, the associated graded algebra of the extended prime is of finite type
over the quotient by that prime. -/
theorem exists_finiteType_normalCone (hJ : IsJ2 A) (P : Ideal A) [P.IsPrime] :
    ∃ h ∉ P, ∀ g : A,
      let B := Localization.Away (g * h)
      let Q := P.map (algebraMap A B)
      IsNoetherianRing (B ⧸ Q) ∧ Algebra.FiniteType (B ⧸ Q) Q.AssociatedGraded := by
  classical
  obtain ⟨h, hh, hfg⟩ := exists_fg_prime_away hJ P
  refine ⟨h, hh, fun g => ?_⟩
  let B := Localization.Away (g * h)
  let Q := P.map (algebraMap A B)
  obtain ⟨hQfg, hQnoeth⟩ := hfg g
  refine ⟨hQnoeth, ?_⟩
  obtain ⟨s, hs⟩ := hQfg
  let a : s → B := Subtype.val
  have ha (i : s) : a i ∈ Q := by
    change i.val ∈ Ideal.map (algebraMap A (Localization.Away (g * h))) P
    rw [← hs]
    exact Ideal.subset_span i.property
  have hspan : Q ≤ Ideal.span (Set.range a) := by
    rw [show Set.range a = (s : Set B) from Subtype.range_coe_subtype, hs]
  let ψ := Ideal.AssociatedGraded.mvPolynomialHom Q ha
  exact Algebra.FiniteType.of_surjective ψ (Ideal.AssociatedGraded.mvPolynomialHom_surjective ha hspan)

/-- Generic freeness applied to the entire normal cone gives a single open for all degrees. -/
theorem exists_basicOpen_free_normalCone (P : Ideal A) [P.IsPrime]
    [Algebra.FiniteType (A ⧸ P) P.AssociatedGraded] :
    ∃ a : A ⧸ P, a ≠ 0 ∧ ∀ Q : PrimeSpectrum (A ⧸ P), a ∉ Q.asIdeal →
      Q ∈ Module.freeLocus (A ⧸ P) P.AssociatedGraded := by
  obtain ⟨_, ⟨a, rfl⟩, ha, hfree⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A ⧸ P)).mem_nhds_iff.mp
      (Module.freeLocus_mem_nhds_bot (B := P.AssociatedGraded) P.AssociatedGraded)
  exact ⟨a, by simpa using ha, fun Q hQ => hfree hQ⟩

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Simultaneous parameter cuts

Prime avoidance in a local base ring supplies parameters that lower the dimensions
of several Noetherian formal quotients at once. The same parameters avoid the
associated primes of a separate Noetherian quotient on an open neighbourhood.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing _root_.DartLean.Ideal RingTheory.Sequence Pointwise

variable {A C U : Type*} [CommRing A] [IsLocalRing A]
  [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [CommRing U] [IsNoetherianRing U]

omit [IsNoetherianRing C] in
private theorem dim_nonpos_of_mem_minimalPrimes (I : Ideal C)
    (h : maximalIdeal C ∈ I.minimalPrimes) : ringKrullDim (C ⧸ I) ≤ 0 := by
  rw [← Module.supportDim_quotient_eq_ringKrullDim]
  apply Module.supportDim_nonpos_of_maximalIdeal_mem_minimalPrimes
  simpa only [Ideal.annihilator_quotient] using h

omit [IsLocalRing C] [IsNoetherianRing C] in
private theorem dim_quotient_sup_span_succ_le (I : Ideal C) (x : C)
    (h : ∀ p ∈ I.minimalPrimes, x ∉ p) :
    ringKrullDim (C ⧸ (I ⊔ Ideal.span {x})) + 1 ≤ ringKrullDim (C ⧸ I) := by
  have he := (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x})).ringKrullDim
  rw [Ideal.map_span, Set.image_singleton] at he
  rw [← he]
  apply TauCeti.ringKrullDim_quotient_span_singleton_succ_le_of_notMem_minimalPrimes
  intro p hp hx
  apply h (p.comap (Ideal.Quotient.mk I)) _ hx
  simpa only [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] using
    Ideal.minimalPrimes_comap_of_surjective Ideal.Quotient.mk_surjective hp

omit [IsLocalRing C] [IsNoetherianRing C] in
private theorem dim_quotient_sup_span_le (I : Ideal C) (x : C) :
    ringKrullDim (C ⧸ (I ⊔ Ideal.span {x})) ≤ ringKrullDim (C ⧸ I) := by
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor le_sup_left)
    (Ideal.Quotient.factor_surjective le_sup_left)

omit [IsNoetherianRing U] in
private theorem comap_prime_lt_maximal (g : A →+* U) {z : A} (hz : z ∈ maximalIdeal A)
    (hunit : IsUnit (g z)) (p : Ideal U) (hp : p.IsPrime) :
    p.comap g < maximalIdeal A := by
  apply lt_of_le_of_ne (le_maximalIdeal (hp.comap g).ne_top)
  intro h
  have hz' : z ∈ p.comap g := h.symm ▸ hz
  exact hp.ne_top (p.eq_top_of_isUnit_mem hz' hunit)

private theorem exists_avoid_finite_primes {S : Set (Ideal A)} (hS : S.Finite)
    (hprime : ∀ p ∈ S, p.IsPrime) (hlt : ∀ p ∈ S, p < maximalIdeal A) :
    ∃ x ∈ maximalIdeal A, ∀ p ∈ S, x ∉ p := by
  by_contra! h
  obtain ⟨p, hp, hle⟩ :=
    (Ideal.subset_union_prime_finite (I := maximalIdeal A) hS (f := id) ⊥ ⊥
      (fun p hp _ _ => hprime p hp)).mp (by
        intro x hx
        obtain ⟨p, hp, hxp⟩ := h x hx
        exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hxp⟩⟩)
  exact (hlt p hp).not_ge hle

private theorem nonZeroDivisor_of_avoids_associatedPrimes {R : Type*} [CommRing R]
    [IsNoetherianRing R] {x : R} (h : ∀ p ∈ associatedPrimes R R, x ∉ p) :
    x ∈ nonZeroDivisors R := by
  by_contra hx
  have hx' : x ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
    rwa [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx'
  obtain ⟨hp, hxp⟩ := Set.mem_iUnion.mp hp
  exact h p hp hxp

/-- One simultaneous cut of finitely many formal quotients and one Noetherian open quotient. -/
theorem exists_parameter_cut {ι : Type*} [Finite ι] (f : A →+* C)
    (hf : (maximalIdeal A).map f = maximalIdeal C) (g : A →+* U)
    {z : A} (hz : z ∈ maximalIdeal A) (hunit : IsUnit (g z))
    (I : ι → Ideal C) (J : Ideal U) :
    ∃ x ∈ maximalIdeal A, Ideal.Quotient.mk J (g x) ∈ nonZeroDivisors (U ⧸ J) ∧
      ∀ i, 0 < ringKrullDim (C ⧸ I i) →
        ringKrullDim (C ⧸ (I i ⊔ Ideal.span {f x})) + 1 ≤ ringKrullDim (C ⧸ I i) := by
  let : IsNoetherianRing (U ⧸ J) := isNoetherianRing_of_surjective U _
    (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let S (i : ι) : Set (Ideal A) :=
    (Ideal.comap f) '' {p | p ∈ (I i).minimalPrimes ∧ p ≠ maximalIdeal C}
  let gJ := (Ideal.Quotient.mk J).comp g
  let T : Set (Ideal A) := (Ideal.comap gJ) '' associatedPrimes (U ⧸ J) (U ⧸ J)
  have hS (i : ι) : (S i).Finite := by
    apply Set.Finite.image
    exact (Ideal.finite_minimalPrimes_of_isNoetherianRing C (I i)).subset fun _ h => h.1
  have hT : T.Finite := (associatedPrimes.finite (U ⧸ J) (U ⧸ J)).image _
  have hprimeS (i : ι) (p : Ideal A) (hp : p ∈ S i) :
      p.IsPrime ∧ p < maximalIdeal A := by
    rcases hp with ⟨p, ⟨hp, hpne⟩, rfl⟩
    refine ⟨hp.isPrime.comap f, lt_of_le_of_ne (le_maximalIdeal (hp.isPrime.comap f).ne_top) ?_⟩
    intro heq
    have hle : maximalIdeal C ≤ p := by
      rw [← hf, Ideal.map_le_iff_le_comap, heq]
    exact hpne (le_antisymm (le_maximalIdeal hp.isPrime.ne_top) hle)
  have hprimeT (p : Ideal A) (hp : p ∈ T) : p.IsPrime ∧ p < maximalIdeal A := by
    rcases hp with ⟨p, hp, rfl⟩
    exact ⟨hp.isPrime.comap gJ, comap_prime_lt_maximal gJ hz (hunit.map (Ideal.Quotient.mk J)) p
      hp.isPrime⟩
  have hfinite : ((⋃ i, S i) ∪ T).Finite := (Set.finite_iUnion hS).union hT
  have hprime (p : Ideal A) (hp : p ∈ (⋃ i, S i) ∪ T) : p.IsPrime ∧ p < maximalIdeal A := by
    rcases hp with hp | hp
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact hprimeS i p hi
    · exact hprimeT p hp
  obtain ⟨x, hxm, hx⟩ := exists_avoid_finite_primes hfinite
    (fun p hp => (hprime p hp).1) (fun p hp => (hprime p hp).2)
  refine ⟨x, hxm, nonZeroDivisor_of_avoids_associatedPrimes ?_, fun i hi => ?_⟩
  · intro p hp hxp
    exact hx _ (Or.inr ⟨p, hp, rfl⟩) hxp
  · apply dim_quotient_sup_span_succ_le
    intro p hp hxp
    have hpne : p ≠ maximalIdeal C := fun heq => hi.not_ge
      (dim_nonpos_of_mem_minimalPrimes (I i) (heq ▸ hp))
    exact hx _ (Or.inl (Set.mem_iUnion.mpr ⟨i, p, ⟨hp, hpne⟩, rfl⟩)) hxp

omit [IsNoetherianRing U] in
private noncomputable def quotSMulTopQuotientEquiv (J : Ideal U) (x : U) :
    QuotSMulTop x (U ⧸ J) ≃ₗ[U] (U ⧸ (J ⊔ Ideal.span {x})) := by
  let K := (Ideal.span {x}).map (Ideal.Quotient.mk J)
  let e : ((U ⧸ J) ⧸ K) ≃ₐ[U] (U ⧸ (J ⊔ Ideal.span {x})) :=
    DoubleQuot.quotQuotEquivQuotSupₐ U J (Ideal.span {x})
  have heq : x • (⊤ : Submodule U (U ⧸ J)) = K.restrictScalars U :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map (Ideal.span {x}))
  let e₁ := Submodule.quotEquivOfEq _ _ heq
  let e₂ : ((U ⧸ J) ⧸ K.restrictScalars U) ≃ₗ[U] ((U ⧸ J) ⧸ K) :=
    LinearEquiv.refl U _
  exact e₁.trans (e₂.trans e.toLinearEquiv)

/-- A list of cuts simultaneously lowers each positive dimension bound and is weakly
regular on the open quotient. A cut remaining in a prime after localization makes the
corresponding localized weakly regular sequence proper. -/
theorem exists_parameter_cuts {ι : Type*} [Finite ι] (f : A →+* C)
    (hf : (maximalIdeal A).map f = maximalIdeal C) (g : A →+* U)
    {z : A} (hz : z ∈ maximalIdeal A) (hunit : IsUnit (g z))
    (I : ι → Ideal C) (J : Ideal U) (b : ι → ℕ)
    (hb : ∀ i, ringKrullDim (C ⧸ I i) ≤ (b i : WithBot ℕ∞)) (n : ℕ) :
    ∃ xs : List A, xs.length = n ∧ (∀ x ∈ xs, x ∈ maximalIdeal A) ∧
      IsWeaklyRegular (U ⧸ J) (xs.map g) ∧
      ∀ i, ringKrullDim (C ⧸ (I i ⊔ (Ideal.ofList xs).map f)) ≤
        (b i - n : ℕ) := by
  induction n generalizing I J b with
  | zero =>
    refine ⟨[], rfl, nofun, IsWeaklyRegular.nil _ _, fun i => ?_⟩
    rw [Ideal.ofList_nil, Ideal.map_bot, sup_bot_eq, Nat.sub_zero]
    exact hb i
  | succ n ih =>
    obtain ⟨x, hxm, hxU, hdim⟩ := exists_parameter_cut f hf g hz hunit I J
    let I' i := I i ⊔ Ideal.span {f x}
    have hb' (i : ι) :
        ringKrullDim (C ⧸ I' i) ≤ (b i - 1 : ℕ) := by
      by_cases hi : 0 < ringKrullDim (C ⧸ I i)
      · cases hbi : b i with
        | zero => exact (hi.not_ge (by simpa only [hbi, Nat.cast_zero] using hb i)).elim
        | succ k =>
          have he : ringKrullDim (C ⧸ I' i) + 1 ≤ (k : WithBot ℕ∞) + 1 := by
            exact (hdim i hi).trans (by simpa only [hbi, Nat.cast_succ] using hb i)
          rw [Nat.succ_sub_one]
          exact ENat.WithBot.add_le_add_one_left_iff.mp (by rwa [add_comm 1, add_comm 1])
      · exact (dim_quotient_sup_span_le (I i) (f x)).trans
          ((le_of_not_gt hi).trans (Nat.cast_nonneg _))
    let J' := J ⊔ Ideal.span {g x}
    obtain ⟨xs, hxs, hmem, hreg, hxsDim⟩ := ih I' J' (fun i => b i - 1) hb'
    refine ⟨x :: xs, by simp [hxs], ?_, ?_, fun i => ?_⟩
    · simp only [List.mem_cons]
      rintro y (rfl | hy)
      exacts [hxm, hmem y hy]
    · simp only [List.map_cons, isWeaklyRegular_cons_iff]
      refine ⟨?_, ((quotSMulTopQuotientEquiv J (g x)).isWeaklyRegular_congr _).mpr hreg⟩
      exact (isRegular_iff_mem_nonZeroDivisors.mpr hxU).left
    · rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_span, Set.image_singleton, ← sup_assoc]
      have h := hxsDim i
      change ringKrullDim (C ⧸ ((I i ⊔ Ideal.span {f x}) ⊔ (Ideal.ofList xs).map f)) ≤ _ at h
      rw [Nat.sub_sub, Nat.add_comm 1] at h
      exact h

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Formal curve cut out by simultaneous parameters

The cuts leave a one-dimensional domain quotient of the selected formal component.
They preserve the prescribed basic open at the resulting prime and make a
transverse ideal have zero-dimensional image on the curve.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing _root_.DartLean.Ideal RingTheory.Sequence

variable {A C U : Type*} [CommRing A] [IsLocalRing A]
  [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [CommRing U] [IsNoetherianRing U]

omit [IsLocalRing C] [IsNoetherianRing C] in
private theorem dim_le_of_ideal_le {I J : Ideal C} (h : I ≤ J) :
    ringKrullDim (C ⧸ J) ≤ ringKrullDim (C ⧸ I) :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

private theorem dim_quotient_sup_ofList_lower (P : Ideal C) (hP : P ≠ ⊤)
    (xs : List C) (hm : ∀ x ∈ xs, x ∈ maximalIdeal C) :
    ringKrullDim (C ⧸ P) ≤ ringKrullDim (C ⧸ (P ⊔ Ideal.ofList xs)) + xs.length := by
  let R := C ⧸ P
  let : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hP
  let : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  let : IsNoetherianRing R := isNoetherianRing_of_surjective C R (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  have hmmap : (maximalIdeal C).map (Ideal.Quotient.mk P) = maximalIdeal R := by
    refine eq_maximalIdeal ?_
    apply (Ideal.map_eq_top_or_isMaximal_of_surjective (f := Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (maximalIdeal.isMaximal C)).resolve_left
    intro ht
    have hh := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (maximalIdeal C)
    rw [ht, Ideal.comap_top, Ideal.mk_ker, sup_eq_left.mpr (le_maximalIdeal hP)] at hh
    exact (maximalIdeal.isMaximal C).ne_top hh.symm
  have h := Module.supportDim_le_supportDim_quotient_add_length (R := R) (M := R)
    (xs.map (Ideal.Quotient.mk P)) (by
      intro r hr
      obtain ⟨x, hxs, rfl⟩ := List.mem_map.mp hr
      rw [← hmmap]
      exact Ideal.mem_map_of_mem _ (hm x hxs))
  have hsmul : (Ideal.ofList (List.map (Ideal.Quotient.mk P) xs)) • (⊤ : Ideal R) =
      (Ideal.ofList xs).map (Ideal.Quotient.mk P) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.map_ofList]
  rw [hsmul, Module.supportDim_self_eq_ringKrullDim, Module.supportDim_quotient_eq_ringKrullDim,
    (DoubleQuot.quotQuotEquivQuotSup P (Ideal.ofList xs)).ringKrullDim, List.length_map] at h
  exact h

omit [IsLocalRing C] [IsNoetherianRing C] in
private theorem dim_quotient_sup_span_add_one_le (P : Ideal C) [P.IsPrime]
    {x : C} (hx : x ∉ P) :
    ringKrullDim (C ⧸ (P ⊔ Ideal.span {x})) + 1 ≤ ringKrullDim (C ⧸ P) := by
  have he := (DoubleQuot.quotQuotEquivQuotSup P (Ideal.span {x})).ringKrullDim
  rw [Ideal.map_span, Set.image_singleton] at he
  rw [← he]
  exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk P x ≠ 0 from
      (Ideal.Quotient.eq_zero_iff_mem.not).mpr hx))

private theorem le_nat_of_succ_le_succ {a : WithBot ℕ∞} {n : ℕ}
    (h : a + 1 ≤ (n + 1 : ℕ)) : a ≤ n := by
  rw [Nat.cast_succ, add_comm a, add_comm (n : WithBot ℕ∞)] at h
  exact ENat.WithBot.add_le_add_one_left_iff.mp h

/-- The selected cuts and the two domain-avoiding parameters in the formal curve
construction. -/
structure FormalCurveCut (f : A →+* C) (g : A →+* U) (P : Ideal C) (I : Ideal C) (z : A) where
  cuts : List A
  cuts_mem : ∀ x ∈ cuts, x ∈ maximalIdeal A
  regular : IsWeaklyRegular U (cuts.map g)
  y : A
  y_mem : y ∈ maximalIdeal A
  curve : PrimeSpectrum C
  dim_curve : ringKrullDim (C ⧸ curve.asIdeal) = 1
  curve_le : P ⊔ (Ideal.ofList cuts).map f ≤ curve.asIdeal
  avoid_open : f z ∉ curve.asIdeal
  avoid_parameter : f y ∉ curve.asIdeal
  dim_support_cut : ringKrullDim (C ⧸ (I ⊔ (Ideal.ofList cuts).map f)) ≤ 0
  dim_final_cut : ringKrullDim (C ⧸ ((Ideal.ofList cuts).map f ⊔ Ideal.span {f y})) ≤ 0

/-- A top formal component admits simultaneous cuts that leave a curve in the
prescribed open and lower the support of the given ideal to dimension zero. -/
theorem exists_formalCurveCut (f : A →+* C) (hf : (maximalIdeal A).map f = maximalIdeal C)
    (g : A →+* U) (P : Ideal C) [P.IsPrime] (I : Ideal C)
    {z₀ z : A} (hz₀ : z₀ ∈ maximalIdeal A) (hzU : IsUnit (g z₀))
    (hzP : f z ∉ P)
    (d : ℕ) (hC : ringKrullDim C = (d + 1 : ℕ)) (hP : ringKrullDim (C ⧸ P) = ringKrullDim C)
    (hI : ringKrullDim (C ⧸ I) ≤ d) :
    Nonempty (FormalCurveCut f g P I z) := by
  let Is : Fin 3 → Ideal C := ![⊥, I, P ⊔ Ideal.span {f z}]
  let ds : Fin 3 → ℕ := ![d + 1, d, d]
  have hb (i : Fin 3) : ringKrullDim (C ⧸ Is i) ≤ (ds i : WithBot ℕ∞) := by
    fin_cases i
    · exact ((RingEquiv.quotientBot C).ringKrullDim.trans hC).le
    · exact hI
    · exact le_nat_of_succ_le_succ ((dim_quotient_sup_span_add_one_le P hzP).trans
        (hP.trans hC).le)
  obtain ⟨xs, hlen, hmem, hreg, hdim⟩ :=
    exists_parameter_cuts f hf g hz₀ hzU Is ⊥ ds hb d
  let L := (Ideal.ofList xs).map f
  have hCcut : ringKrullDim (C ⧸ L) ≤ 1 := by
    have h := hdim 0
    change ringKrullDim (C ⧸ (⊥ ⊔ L)) ≤ ((d + 1 - d : ℕ) : WithBot ℕ∞) at h
    rwa [bot_sup_eq, Nat.add_sub_cancel_left, Nat.cast_one] at h
  have hIcut : ringKrullDim (C ⧸ (I ⊔ L)) ≤ 0 := by
    have h := hdim 1
    change ringKrullDim (C ⧸ (I ⊔ L)) ≤ ((d - d : ℕ) : WithBot ℕ∞) at h
    simpa only [Nat.sub_self, Nat.cast_zero] using h
  have hZcut : ringKrullDim (C ⧸ (P ⊔ L ⊔ Ideal.span {f z})) ≤ 0 := by
    have h := hdim 2
    change ringKrullDim (C ⧸ (P ⊔ Ideal.span {f z} ⊔ L)) ≤ ((d - d : ℕ) : WithBot ℕ∞) at h
    rw [Nat.sub_self, Nat.cast_zero] at h
    let e := Ideal.quotEquivOfEq (show (P ⊔ L ⊔ Ideal.span {f z}) = P ⊔ Ideal.span {f z} ⊔ L by
      ac_rfl)
    exact e.ringKrullDim.le.trans h
  have hPlower : 1 ≤ ringKrullDim (C ⧸ (P ⊔ L)) := by
    have hd := dim_quotient_sup_ofList_lower P (Ideal.IsPrime.ne_top inferInstance)
      (xs.map f) (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        rw [← hf]
        exact Ideal.mem_map_of_mem _ (hmem a ha))
    rw [← Ideal.map_ofList, List.length_map, hlen, hP, hC, Nat.cast_succ, add_comm (d : WithBot ℕ∞)] at hd
    exact ENat.WithBot.add_le_add_natCast_right_iff.mp hd
  have hCpos : 0 < ringKrullDim (C ⧸ L) :=
    zero_lt_one.trans_le (hPlower.trans (dim_le_of_ideal_le le_sup_right))
  obtain ⟨y, hym, _, hy⟩ := exists_parameter_cut f hf g hz₀ hzU (fun _ : Unit => L) (⊥ : Ideal U)
  have hYcut : ringKrullDim (C ⧸ (L ⊔ Ideal.span {f y})) ≤ 0 := by
    have h := (hy () hCpos).trans hCcut
    exact le_nat_of_succ_le_succ (n := 0) h
  have hPlower' : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ (P ⊔ L)) := by simpa using hPlower
  obtain ⟨Q, hQL, hdimQ⟩ := PrimeSpectrum.exists_le_and_le_ringKrullDim_quotient hPlower'
  have hQdim : ringKrullDim (C ⧸ Q.asIdeal) = 1 :=
    le_antisymm ((dim_le_of_ideal_le (le_sup_right.trans hQL)).trans hCcut) (by simpa using hdimQ)
  have hQz : f z ∉ Q.asIdeal := by
    intro hzQ
    have hh := (dim_le_of_ideal_le (sup_le hQL ((Ideal.span_singleton_le_iff_mem _).mpr hzQ))).trans hZcut
    rw [hQdim] at hh
    exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 1 by decide)) hh
  have hQy : f y ∉ Q.asIdeal := by
    intro hyQ
    have hh := (dim_le_of_ideal_le
      (sup_le (le_sup_right.trans hQL) ((Ideal.span_singleton_le_iff_mem _).mpr hyQ))).trans hYcut
    rw [hQdim] at hh
    exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 1 by decide)) hh
  have e : (U ⧸ (⊥ : Ideal U)) ≃ₗ[U] U := Submodule.quotEquivOfEqBot _ rfl
  exact ⟨⟨xs, hmem, (e.isWeaklyRegular_congr _).mp hreg, y, hym, Q, hQdim, hQL,
    hQz, hQy, hIcut, hYcut⟩⟩

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Support and separated powers on the formal curve

A finite ideal with zero localization at all top-dimensional components has
smaller-dimensional support. The contracted prime of the formal curve then gives
separated powers of a nonzero parameter in the corresponding base quotient.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing _root_.Ideal

variable {A C U : Type*} [CommRing A] [IsLocalRing A]
  [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [CommRing U]

omit [IsLocalRing C] in
private theorem annihilator_not_le_of_map_eq_bot (I p : Ideal C) [p.IsPrime]
    (h : I.map (algebraMap C (Localization.AtPrime p)) = ⊥) : ¬ I.annihilator ≤ p := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have ex (x : s) : ∃ t : p.primeCompl, (t : C) * (x : C) = 0 := by
    have hm := Ideal.mem_map_of_mem (algebraMap C (Localization.AtPrime p))
      (show (x : C) ∈ I from hs ▸ Ideal.subset_span x.property)
    rw [h, Ideal.mem_bot] at hm
    simpa only [mul_comm] using (IsLocalization.map_eq_zero_iff p.primeCompl _ _).mp hm
  choose t ht using ex
  let c : p.primeCompl := ∏ x : s, t x
  have hc : (c : C) ∈ I.annihilator := by
    rw [← hs, Submodule.mem_annihilator_span]
    intro x
    obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem (fun x : s => (t x : C)) (Finset.mem_univ x)
    change (c : C) * (x : C) = 0
    rw [show (c : C) = ∏ x : s, (t x : C) by exact map_prod p.primeCompl.subtype _ _, ha]
    rw [mul_comm (t x : C) a, mul_assoc, ht, mul_zero]
  exact fun hle => c.property (hle hc)

omit [IsLocalRing C] in
/-- The annihilator quotient loses at least one dimension if the ideal vanishes
on all top-dimensional minimal components after localization. -/
theorem dim_annihilator_of_vanish_top (I : Ideal C) (d : ℕ)
    (hd : ringKrullDim C = (d + 1 : ℕ))
    (hv : ∀ p ∈ minimalPrimes C, ringKrullDim (C ⧸ p) = ringKrullDim C →
      ∀ _ : p.IsPrime, I.map (algebraMap C (Localization.AtPrime p)) = ⊥) :
    ringKrullDim (C ⧸ I.annihilator) ≤ d := by
  by_contra! h
  have hbig : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ I.annihilator) := by
    have h' := Order.succ_le_of_lt h
    change Order.succ ((d : ℕ∞) : WithBot ℕ∞) ≤ _ at h'
    have he : Order.succ ((d : ℕ∞) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      exact congrArg (fun e : ℕ∞ => (e : WithBot ℕ∞)) (ENat.succ_natCast d)
    rwa [he] at h'
  obtain ⟨p, hp, hpdim⟩ := PrimeSpectrum.exists_le_and_le_ringKrullDim_quotient hbig
  have heq : ringKrullDim (C ⧸ p.asIdeal) = ringKrullDim C :=
    le_antisymm (ringKrullDim_quotient_le _) (hd.symm ▸ hpdim)
  have htop : p.asIdeal ∈ minimalPrimes C := by
    have hsupp : p ∈ Module.support C C := by
      rw [Module.mem_support_iff_of_finite, Module.annihilator_eq_bot.mpr inferInstance]
      exact bot_le
    have hdim : Module.supportDim C C ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [Module.supportDim_self_eq_ringKrullDim, hd]
    have hm := Module.mem_minimalPrimes_annihilator_of_ringKrullDim_quotient_eq
      hdim hsupp (heq.trans hd)
    simpa only [Module.annihilator_eq_bot.mpr inferInstance] using hm
  exact annihilator_not_le_of_map_eq_bot I p.asIdeal
    (hv p.asIdeal htop heq p.isPrime) hp

/-- In a Noetherian formal curve quotient, a nonzero parameter in the maximal
ideal has separated powers, and this descends to the embedded base quotient. -/
theorem FormalCurveCut.contracted_separated_powers {f : A →+* C}
    {g : A →+* U} {P I : Ideal C} {z : A} (c : FormalCurveCut f g P I z)
    (hf : (maximalIdeal A).map f = maximalIdeal C) :
    let q := c.curve.asIdeal.comap f
    Ideal.Quotient.mk q c.y ≠ 0 ∧
      ∀ b : A ⧸ q, (∀ n : ℕ, (Ideal.Quotient.mk q c.y) ^ n ∣ b) → b = 0 := by
  let Q := c.curve.asIdeal
  let q := Q.comap f
  let R := C ⧸ Q
  have hQ : Q.IsPrime := c.curve.isPrime
  let : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
  let : IsNoetherianRing R := isNoetherianRing_of_surjective C R (Ideal.Quotient.mk Q)
    Ideal.Quotient.mk_surjective
  let g' := Ideal.quotientMap Q f (show q ≤ Q.comap f from le_rfl)
  have hgy : g' (Ideal.Quotient.mk q c.y) ∈ maximalIdeal R := by
    have hy : f c.y ∈ maximalIdeal C := by
      rw [← hf]
      exact Ideal.mem_map_of_mem f c.y_mem
    change Ideal.Quotient.mk Q (f c.y) ∈ maximalIdeal R
    have hm : (maximalIdeal C).map (Ideal.Quotient.mk Q) = maximalIdeal R := by
      refine eq_maximalIdeal ?_
      apply (Ideal.map_eq_top_or_isMaximal_of_surjective (f := Ideal.Quotient.mk Q)
        Ideal.Quotient.mk_surjective (maximalIdeal.isMaximal C)).resolve_left
      intro ht
      have hh := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk Q)
        Ideal.Quotient.mk_surjective (maximalIdeal C)
      rw [ht, Ideal.comap_top, Ideal.mk_ker, sup_eq_left.mpr (le_maximalIdeal hQ.ne_top)] at hh
      exact (maximalIdeal.isMaximal C).ne_top hh.symm
    rw [← hm]
    exact Ideal.mem_map_of_mem _ hy
  refine ⟨?_, fun b hb => ?_⟩
  · intro h
    have hy : c.y ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact c.avoid_parameter hy
  apply (Ideal.quotientMap_injective (I := Q) (f := f) : Function.Injective g')
  rw [map_zero, ← Ideal.mem_bot (R := R),
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (I := maximalIdeal R) (maximalIdeal.isMaximal R).ne_top]
  rw [Submodule.mem_iInf]
  intro n
  exact (maximalIdeal R ^ n).mem_of_dvd
    (by simpa only [map_pow] using map_dvd g' (hb n)) (Ideal.pow_mem_pow hgy n)

/-- The preimage of the intersection of the powers of a principal ideal in a cut quotient. -/
def dividedPowerIdeal (L : Ideal A) (y : A) : Ideal A :=
  ⨅ n : ℕ, L ⊔ Ideal.span {y ^ n}

omit [IsLocalRing A] in
/-- Membership in the divided-power ideal is divisibility by each power in the cut quotient. -/
theorem mem_dividedPowerIdeal_iff {L : Ideal A} {y a : A} :
    a ∈ dividedPowerIdeal L y ↔
      ∀ n : ℕ, (Ideal.Quotient.mk L y) ^ n ∣ Ideal.Quotient.mk L a := by
  rw [dividedPowerIdeal, Submodule.mem_iInf]
  apply forall_congr'
  intro n
  let π := Ideal.Quotient.mk L
  have he : (Ideal.span {y ^ n}).map π = Ideal.span {(π y) ^ n} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow]
  rw [← Ideal.mem_span_singleton, ← he, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

omit [IsNoetherianRing C] in
/-- Every prime containing an ideal with zero-dimensional quotient is maximal. -/
theorem maximalIdeal_le_radical_of_dim_nonpos (I : Ideal C)
    (h : ringKrullDim (C ⧸ I) ≤ 0) : maximalIdeal C ≤ I.radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨hp, hpr⟩ => ?_
  let : p.IsPrime := hpr
  have hdim : Ring.KrullDimLE 0 (C ⧸ p) := Ring.krullDimLE_iff.mpr
    ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor hp)
      (Ideal.Quotient.factor_surjective hp)).trans h)
  exact (eq_maximalIdeal (Ideal.Quotient.maximal_of_isField p
    (Ring.KrullDimLE.isField_of_isDomain (R := C ⧸ p)))).symm.le

/-- A power containment for an extended ideal descends from the adic completion.
The finite-level comparison yields containment modulo the next power, and
Nakayama eliminates that final power. -/
theorem pow_le_of_pow_le_map_completion (hm : (maximalIdeal A).FG) (I : Ideal A) (n : ℕ)
    (h : (maximalIdeal A ^ n).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ≤
      I.map (algebraMap A (AdicCompletion (maximalIdeal A) A))) :
    maximalIdeal A ^ n ≤ I := by
  let m := maximalIdeal A
  let f := algebraMap A (AdicCompletion m A)
  have hc : m ^ n ≤ I ⊔ m ^ (n + 1) :=
    Ideal.le_comap_map.trans <| (Ideal.comap_mono h).trans <|
      (Ideal.comap_map_algebraMap_adicCompletion_le (I := m) I).trans
        (iInf_le (fun k : ℕ => I ⊔ m ^ k) (n + 1))
  refine Submodule.le_of_le_smul_of_le_jacobson (I := m) (hm.pow (n := n)) ?_ ?_
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  · change m ^ n ≤ I ⊔ m • m ^ n
    rw [Ideal.smul_eq_mul, ← pow_succ']
    exact hc

/-- A maximal-adic power inside the last cut makes the maximal and parameter
filtrations cofinal modulo the previous cuts. -/
theorem pow_mul_le_sup_span_pow (L : Ideal A) (y : A) {N : ℕ}
    (h : maximalIdeal A ^ N ≤ L ⊔ Ideal.span {y}) (n : ℕ) :
    maximalIdeal A ^ (N * n) ≤ L ⊔ Ideal.span {y ^ n} := by
  let π := Ideal.Quotient.mk L
  have hh := Ideal.map_mono (f := π) h
  change (maximalIdeal A ^ N).map π ≤ (L ⊔ Ideal.span {y}).map π at hh
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
    Ideal.map_span, Set.image_singleton] at hh
  have hh' := Ideal.pow_right_mono hh n
  rw [← Ideal.map_pow, ← pow_mul, Ideal.span_singleton_pow, ← map_pow,
    ← Set.image_singleton (f := π), ← Ideal.map_span] at hh'
  exact (Ideal.map_le_iff_le_comap.mp hh').trans (by
    dsimp only [π]
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_comm])

/-- The formal support killed by the last parameter contributes a multiple of
the original ideal to the divided-power ideal in the base cut quotient. -/
theorem exists_mul_le_dividedPowerIdeal_of_dim {y : A} (hy : y ∈ maximalIdeal A)
    (hm : (maximalIdeal A).FG) (H L : Ideal A)
    (hSupport : let C := AdicCompletion (maximalIdeal A) A
      let f := algebraMap A C
      ringKrullDim (C ⧸ ((H.map f).annihilator ⊔ L.map f)) ≤ 0)
    (hLast : let C := AdicCompletion (maximalIdeal A) A
      let f := algebraMap A C
      ringKrullDim (C ⧸ (L.map f ⊔ Ideal.span {f y})) ≤ 0) :
    ∃ l : ℕ, Ideal.span {y ^ l} * H ≤ dividedPowerIdeal L y := by
  let m := maximalIdeal A
  let C := AdicCompletion m A
  let f := algebraMap A C
  let : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hm
  let : IsNoetherianRing C := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hm
  have hmap : m.map f = maximalIdeal C :=
    (TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl hm).symm
  obtain ⟨l, hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (maximalIdeal_le_radical_of_dim_nonpos _ hSupport) (IsNoetherian.noetherian _)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (maximalIdeal_le_radical_of_dim_nonpos _ hLast) (IsNoetherian.noetherian _)
  have hN' : m ^ N ≤ L ⊔ Ideal.span {y} := by
    apply pow_le_of_pow_le_map_completion hm
    rw [Ideal.map_pow, hmap, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    exact hN
  have hyC : f y ∈ maximalIdeal C := by
    rw [← hmap]
    exact Ideal.mem_map_of_mem f hy
  have hkill : ((Ideal.span {y ^ l} * H).map f) ≤ L.map f := by
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow]
    refine (Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr
      (hl (Ideal.pow_mem_pow hyC l))) le_rfl).trans ?_
    rw [Ideal.sup_mul]
    refine sup_le ?_ Ideal.mul_le_left
    apply Ideal.mul_le.mpr
    intro x hx a ha
    have hxa : x * a = 0 := Submodule.mem_annihilator.mp hx a ha
    rw [hxa]
    exact (L.map f).zero_mem
  refine ⟨l, le_iInf fun n => ?_⟩
  have hK := Ideal.map_le_iff_le_comap.mp hkill
  exact hK.trans ((Ideal.comap_map_algebraMap_adicCompletion_le (I := m) L).trans
    ((iInf_le (fun k : ℕ => L ⊔ m ^ k) (N * n)).trans
      (sup_le le_sup_left (pow_mul_le_sup_span_pow L y hN' n))))

end DartLean.J2JapaneseSemiNoetherian

end
