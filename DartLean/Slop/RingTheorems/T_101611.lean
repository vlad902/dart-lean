module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Excellence.RegularLocusCriterion
public import DartLean.Slop.Modules.CoherentRules
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.RingTheorems.T_100118
public import DartLean.Slop.RingTheorems.T_100078
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.Rings.R_130.ReducedIndependence
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public section

/-! # Semilocal almost maximal rings of dimension one are J-1

An almost maximal ring is either a domain or maximal by the linear compactness extension
lemma. In the latter case its reduced quotient has finite uniform dimension. Its minimal
primes are element annihilators and there can only be finitely many of them. In dimension
at most one every prime is then in the finite set of minimal and maximal ideals.
The complement of the regular locus is the finite union of the closures of its points.

The Lean theorem allows dimension at most one. DaRT records the exact dimension-one case.
The proof combines the linear compactness criterion with specialization of
singular points. No source was found stating this rule. -/

namespace DartLean

universe u

variable {A : Type u} [CommRing A]

private theorem finite_minimalPrimes_of_reduced_of_P_85 [IsReduced A]
    (hdim : P_85.left A) : (minimalPrimes A).Finite := by
  classical
  have hwf := wellFoundedGT_leftAnnihilator_of_isLeftNonsingular hdim
    (isLeftNonsingular_of_isReduced (R := A) inferInstance)
  have hann (P : Ideal A) (hP : P ∈ minimalPrimes A) :
      ∃ t ∉ P, ∀ x, x * t = 0 ↔ x ∈ P := by
    let : P.IsPrime := hP.1.1
    have : Ring.KrullDimLE 0 (Localization.AtPrime P) :=
      Ring.KrullDimLE.of_isLocalization P hP (Localization.AtPrime P)
    let : Field (Localization.AtPrime P) := Ring.KrullDimLE.isField_of_isReduced.toField
    obtain ⟨t, ht, h⟩ := CoherentRules.exists_ann_eq_ker hwf P
    exact ⟨t, ht, fun x => by rw [h, ← eq_ker_of_mem_minimalPrimes_of_le P hP le_rfl]⟩
  by_contra hinf
  let e : ℕ ↪ minimalPrimes A := (show (minimalPrimes A).Infinite from hinf).natEmbedding
  choose t ht hmul using fun n => hann (e n).val (e n).property
  have horth i j (hij : i ≠ j) : t i * t j = 0 := by
    have hne : (e i : Ideal A) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
    have hnot : ¬ (e i : Ideal A) ≤ e j := fun h =>
      hne (le_antisymm h ((e j).property.2 (e i).property.1 h))
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hnot
    have hp : (e j : Ideal A).IsPrime := (e j).property.1.1
    have hmem : x * t i ∈ (e j : Ideal A) := by
      rw [(hmul i x).mpr hx]
      exact Ideal.zero_mem _
    exact (hmul j (t i)).mpr ((hp.mem_or_mem hmem).resolve_left hx')
  exact not_P_85_of_isReduced_of_orthogonal t
    (fun i h => ht i (h ▸ Ideal.zero_mem _)) horth hdim

private theorem finite_minimalPrimes_of_P_174 (h : P_174 A) : (minimalPrimes A).Finite := by
  by_cases hd : P_8 A
  · let : IsDomain A := hd
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    exact Set.finite_singleton _
  · have hlc : IsLinearlyCompact A A := (T_100118 ⟨h, hd⟩).2
    let I : Ideal A := (⊥ : Ideal A).radical
    let : IsReduced (A ⧸ I) :=
      (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical _)
    have hfin := finite_minimalPrimes_of_reduced_of_P_85 (T_520 (hlc.quotient I))
    simpa only [I, Ideal.radical_minimalPrimes] using
      (show I.minimalPrimes.Finite from I.minimalPrimes_eq_comap ▸ hfin.image _)

private theorem open_regularLocus_of_finite [Finite (PrimeSpectrum A)] :
    IsOpen (regularLocus A) := by
  have hstab := stableUnderGeneralization_regularLocus (R := A)
  have hcompl : (regularLocus A)ᶜ = ⋃ z ∈ (regularLocus A)ᶜ, closure {z} := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · exact Set.mem_biUnion hz (subset_closure (Set.mem_singleton z))
    · refine Set.iUnion₂_subset fun z hz y hy hyreg => hz ?_
      exact hstab (specializes_iff_mem_closure.mpr hy) hyreg
  rw [← isClosed_compl_iff, hcompl]
  exact (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure

variable {R : Type u} [Ring R]

/-- A semilocal almost maximal ring of dimension at most one is J-1. -/
theorem T_101611 : P_24 R ∧ P_174 R ∧ ringClassicalKrullDim R ≤ 1 → P_141 R := by
  rintro ⟨h24, h174, hdim⟩
  have hc : IsMulCommutative R := h174.1
  let : CommRing R := IsMulCommutative.instCommRing
  have hdim' : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  have hmax := CoherentRules.finite_maximal_of_isArtinianRing_quotient (R := R) h24
  let : Finite ↥(minimalPrimes R ∪ {I : Ideal R | I.IsMaximal}) :=
    ((finite_minimalPrimes_of_P_174 h174).union hmax).to_subtype
  let : Finite (PrimeSpectrum R) := Finite.of_injective
    (fun p ↦ (⟨p.asIdeal, Ring.krullDimLE_one_iff.mp hdim' p.asIdeal p.isPrime⟩ :
      ↥(minimalPrimes R ∪ {I : Ideal R | I.IsMaximal})))
    (fun _ _ hpq ↦ PrimeSpectrum.ext (congrArg Subtype.val hpq))
  exact ⟨hc, open_regularLocus_of_finite⟩

/-- A semilocal almost maximal ring of classical Krull dimension one is J-1. -/
@[dart_ring_theorem]
theorem T_101611_2 : P_24 R ∧ P_174 R ∧ ringClassicalKrullDim R = 1 → P_141 R :=
  fun ⟨h24, h174, hdim⟩ => T_101611 ⟨h24, h174, hdim.le⟩

end DartLean
