module

public import DartLean.Slop.CommutativeAlgebra.GorensteinQuotient
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Gorenstein

@[expose] public section

universe u

namespace DartLean

open CategoryTheory IsLocalRing

/-! # Hypersurfaces in regular rings are Gorenstein

Bruns–Herzog, *Cohen–Macaulay Rings*, Prop. 3.1.19(b): for a nonzerodivisor `f` in the maximal
ideal of a Noetherian local ring `R`, `R ⧸ (f)` is Gorenstein iff `R` is.  The direction
`R ⟹ R ⧸ (f)` is Rees' change of rings `injdim_{R/(f)} R/(f) + 1 = injdim_R R`
(`injectiveDimension_quotSMulTop_succ_eq_injectiveDimension`, mathlib PR #32098), the converse of
`isGorensteinLocalRing_of_quotient_span_singleton`.  Globalising over primes: a regular domain
modulo a nonzero element is a Gorenstein ring. -/

/-- `R` Gorenstein local and `f ∈ 𝔪` a nonzerodivisor ⟹ `R ⧸ (f)` Gorenstein local. -/
theorem isGorensteinLocalRing_quotient_span_singleton {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsGorensteinLocalRing R] {f : R} (hf : f ∈ nonZeroDivisors R)
    (hmem : f ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span ({f} : Set R))] :
    IsGorensteinLocalRing (R ⧸ Ideal.span ({f} : Set R)) := by
  have hreg : IsSMulRegular R f := by
    intro x y hxy
    simp only [smul_eq_mul] at hxy
    have h0 : f * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    have := (mem_nonZeroDivisors_iff.mp hf).1 (x - y) h0
    exact sub_eq_zero.mp this
  have key := injectiveDimension_quotSMulTop_succ_eq_injectiveDimension (R := R)
    (M := ModuleCat.of R R) hreg hreg hmem
  have hiso : injectiveDimension
      (ModuleCat.of (R ⧸ Ideal.span ({f} : Set R)) (QuotSMulTop f (ModuleCat.of R R))) =
      injectiveDimension (ModuleCat.of (R ⧸ Ideal.span ({f} : Set R))
        (R ⧸ Ideal.span ({f} : Set R))) :=
    ModuleCat.injectiveDimension_eq_of_linearEquiv (quotSMulTopSelfEquiv f)
  rw [hiso] at key
  refine (isGorensteinLocalRing_def _).mpr fun htop => ?_
  have hR := (isGorensteinLocalRing_def R).mp ‹_›
  rw [← key, htop] at hR
  exact hR rfl

/-- **A regular domain modulo a nonzero element is Gorenstein** (Bruns–Herzog 3.1.19(b),
3.1.20). -/
theorem isGorensteinRing_quotient_of_isRegularRing {R : Type u} [CommRing R] [IsDomain R]
    [IsRegularRing R] {f : R} (hf : f ≠ 0) : IsGorensteinRing (R ⧸ Ideal.span ({f} : Set R)) := by
  refine (isGorensteinRing_def _).mpr fun P hP => ?_
  have := hP
  set p : Ideal R := P.comap (Ideal.Quotient.mk (Ideal.span ({f} : Set R))) with hp
  have : p.IsPrime := Ideal.comap_isPrime _ _
  set S := Localization.AtPrime p
  have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization p
  have : IsGorensteinLocalRing S := IsRegularLocalRing.isGorensteinLocalRing S
  have hfp : f ∈ p := by
    have h0 : (Ideal.Quotient.mk (Ideal.span ({f} : Set R))) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    simp only [p, Ideal.mem_comap, h0]
    exact P.zero_mem
  have hmem : algebraMap R S f ∈ maximalIdeal S := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p S]
    exact Ideal.mem_map_of_mem _ hfp
  have hnz : algebraMap R S f ∈ nonZeroDivisors S := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [Ne, IsLocalization.to_map_eq_zero_iff S p.primeCompl_le_nonZeroDivisors]
    exact hf
  have hmap : (Ideal.span ({f} : Set R)).map (algebraMap R S) = Ideal.span ({algebraMap R S f} : Set S) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hne : Ideal.span ({algebraMap R S f} : Set S) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal _).mp hmem
  have : Nontrivial (S ⧸ Ideal.span ({algebraMap R S f} : Set S)) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (S ⧸ Ideal.span ({algebraMap R S f} : Set S)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hG := isGorensteinLocalRing_quotient_span_singleton hnz hmem
  rw [← hmap] at hG
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ Ideal.span ({f} : Set R)) p.primeCompl = P.primeCompl := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa [p, Ideal.primeCompl] using hr
    · intro hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨r, by simpa [p, Ideal.primeCompl] using hx, rfl⟩
  have hloc : IsLocalization P.primeCompl (S ⧸ (Ideal.span ({f} : Set R)).map (algebraMap R S)) := by
    rw [← hsub]; infer_instance
  exact IsGorensteinLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (S ⧸ (Ideal.span ({f} : Set R)).map (algebraMap R S))).symm.toRingEquiv

end DartLean
