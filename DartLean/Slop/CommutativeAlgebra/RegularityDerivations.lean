module

public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.Derivation.Ideal

@[expose] public section

universe u v

open IsLocalRing Polynomial

/-! # Regularity and derivations (Stacks §15.49)

This file develops the fragment of "regular ring homomorphism" theory that Stacks calls
*Regularity and derivations*, and which the G-ring / excellence cluster of this repo needs:

* `Derivation.apply_mem_of_mem_sq` — `D (I ^ 2) ⊆ I`, the Leibniz computation behind everything else;
* `isRegularRing_quotient_span_singleton_of_derivation` — Stacks
  [07PF](https://stacks.math.columbia.edu/tag/07PF) (Lemma 15.49.2), *"the Jacobian criterion for
  hypersurfaces, done right"*: if `R` is regular, `f ∈ R`, and some derivation `D : R → R` has
  `D f` a unit of `R ⧸ (f)`, then `R ⧸ (f)` is regular;
* `Derivation.polyLift` — a derivation of `R` extends to `R[X]` by killing `X`;
* `isRegularRing_quotient_X_pow_sub_of_derivation` — Stacks
  [07PG](https://stacks.math.columbia.edu/tag/07PG) (Lemma 15.49.4): if `D f` is a unit of `R`
  then `R[z] ⧸ (z ^ n - f)` is regular.  This is the step that makes purely inseparable base
  change tractable in characteristic `p`;
* `isRegularRing_quotient_of_derivative_isUnit` — the same criterion run with `d/dX`, i.e.
  `R[X] ⧸ (g)` is regular whenever `g'` is a unit mod `g` (a separable polynomial over a regular
  ring).

Nothing here needs smoothness: the only input about polynomial rings is Mathlib's
`Polynomial.isRegularRing_of_isRegularRing`, which is the single instance of Stacks 07NF that the
argument consumes. -/

namespace Derivation

variable {S : Type v} {R : Type u} [CommRing S] [CommRing R] [Algebra S R]

/-- A derivation of `R` extends to `R[X]` by acting on the coefficients (so `X ↦ 0`).  This is
the polynomial analogue of Stacks [07PE](https://stacks.math.columbia.edu/tag/07PE) and the
extension used in Stacks 07PG. -/
noncomputable def polyLift (D : Derivation S R R) : Derivation S R[X] R[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp]
theorem polyLift_C (D : Derivation S R R) (a : R) : D.polyLift (C a) = C (D a) := by
  simp [polyLift, ← Polynomial.monomial_zero_left, PolynomialModule.equivPolynomialSelf]
  rfl

@[simp]
theorem polyLift_X (D : Derivation S R R) : D.polyLift (X : R[X]) = 0 := by
  simp [polyLift, ← Polynomial.monomial_one_one_eq_X, PolynomialModule.equivPolynomialSelf]

theorem polyLift_X_pow (D : Derivation S R R) (n : ℕ) : D.polyLift ((X : R[X]) ^ n) = 0 := by
  simp [Derivation.leibniz_pow]

end Derivation

namespace DartLean

variable {S : Type v} {R : Type u} [CommRing S] [CommRing R] [Algebra S R]

/-- **Stacks [07PF](https://stacks.math.columbia.edu/tag/07PF), local form.**  If `R` is a regular
local ring, `f` lies in the maximal ideal and some derivation `D` sends `f` outside the maximal
ideal, then `R ⧸ (f)` is regular local.

Indeed `f ∉ 𝔪 ^ 2`, since otherwise `D f ∈ 𝔪` by `Derivation.apply_mem_of_mem_sq`; now apply the
standard criterion (Algebra 10.106.3, available as `quotient_span_singleton`). -/
theorem isRegularLocalRing_quotient_of_derivation [IsRegularLocalRing R] (D : Derivation S R R)
    {f : R} (hf : f ∈ maximalIdeal R) (hDf : D f ∉ maximalIdeal R) :
    IsRegularLocalRing (R ⧸ Ideal.span {f}) :=
  (quotient_span_singleton R hf fun hsq ↦ hDf (D.apply_mem_of_mem_sq hsq)).1

/-- If `D f` is a unit of `R ⧸ (f)` then `D f` avoids every prime containing `f`. -/
theorem notMem_of_isUnit_quotient {D : Derivation S R R} {f : R}
    (hDf : IsUnit ((Ideal.Quotient.mk (Ideal.span {f})) (D f))) (p : Ideal R) [p.IsPrime]
    (hfp : f ∈ p) : D f ∉ p := by
  intro hmem
  have hle : Ideal.span {f} ≤ p := by simpa [Ideal.span_le] using hfp
  have h2 := hDf.map (Ideal.Quotient.factor hle)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem] at h2
  exact not_isUnit_zero h2

/-- **Localization commutes with quotients.**  For a prime `P` of `R ⧸ I` lying under `p`, the
local ring `(R ⧸ I)_P` is `R_p ⧸ I R_p`, so regularity of the latter gives regularity of the
former. -/
theorem isRegularLocalRing_localization_of_quotient {R : Type u} [CommRing R] (I : Ideal R)
    (P : Ideal (R ⧸ I)) [P.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (P.comap (Ideal.Quotient.mk I)) ⧸
      I.map (algebraMap R (Localization.AtPrime (P.comap (Ideal.Quotient.mk I)))))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ I) (P.comap (Ideal.Quotient.mk I)).primeCompl
      = P.primeCompl := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa [Ideal.primeCompl] using hr
    · intro hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨r, by simpa [Ideal.primeCompl] using hx, rfl⟩
  have hloc : IsLocalization P.primeCompl
      (Localization.AtPrime (P.comap (Ideal.Quotient.mk I)) ⧸
        I.map (algebraMap R (Localization.AtPrime (P.comap (Ideal.Quotient.mk I))))) := by
    rw [← hsub]; infer_instance
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (Localization.AtPrime (P.comap (Ideal.Quotient.mk I)) ⧸
        I.map (algebraMap R (Localization.AtPrime
          (P.comap (Ideal.Quotient.mk I)))))).symm.toRingEquiv

/-- **Stacks [07PF](https://stacks.math.columbia.edu/tag/07PF)** (Lemma 15.49.2), *the Jacobian
criterion for hypersurfaces, done right*: let `R` be a regular ring, `f ∈ R`, and suppose some
derivation `D : R → R` makes `D f` a unit of `R ⧸ (f)`.  Then `R ⧸ (f)` is a regular ring. -/
@[stacks 07PF]
theorem isRegularRing_quotient_span_singleton_of_derivation [IsRegularRing R]
    (D : Derivation S R R) (f : R)
    (hDf : IsUnit ((Ideal.Quotient.mk (Ideal.span {f})) (D f))) :
    IsRegularRing (R ⧸ Ideal.span {f}) := by
  classical
  rw [isRegularRing_iff]
  intro P hP
  have := hP
  refine isRegularLocalRing_localization_of_quotient _ P ?_
  have hpprime : (P.comap (Ideal.Quotient.mk (Ideal.span {f}))).IsPrime :=
    Ideal.comap_isPrime _ _
  have hfp : f ∈ P.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
    have h0 : (Ideal.Quotient.mk (Ideal.span {f})) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    simp only [Ideal.mem_comap, h0]
    exact P.zero_mem
  have hDfp := notMem_of_isUnit_quotient hDf _ hfp
  have hmax := IsLocalization.AtPrime.map_eq_maximalIdeal
    (P.comap (Ideal.Quotient.mk (Ideal.span {f})))
    (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {f}))))
  have hmem : algebraMap R (Localization.AtPrime
      (P.comap (Ideal.Quotient.mk (Ideal.span {f})))) f ∈
      maximalIdeal (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {f})))) := by
    rw [← hmax]; exact Ideal.mem_map_of_mem _ hfp
  have hnmem : algebraMap R (Localization.AtPrime
      (P.comap (Ideal.Quotient.mk (Ideal.span {f})))) f ∉
      (maximalIdeal (Localization.AtPrime
        (P.comap (Ideal.Quotient.mk (Ideal.span {f}))))) ^ 2 := by
    rw [← hmax, ← Ideal.map_pow]
    intro hcon
    obtain ⟨s, hs, hsf⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (P.comap (Ideal.Quotient.mk (Ideal.span {f}))).primeCompl _ _ _).mp hcon
    have hD := D.apply_mem_of_mem_sq (I := P.comap (Ideal.Quotient.mk (Ideal.span {f}))) hsf
    rw [D.leibniz] at hD
    simp only [smul_eq_mul] at hD
    have hsD : s * D f ∈ P.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
      have hfs : f * D s ∈ P.comap (Ideal.Quotient.mk (Ideal.span {f})) :=
        Ideal.mul_mem_right _ _ hfp
      simpa using Ideal.sub_mem _ hD hfs
    rcases hpprime.mem_or_mem hsD with h | h
    · exact hs h
    · exact hDfp h
  have hquot := (quotient_span_singleton
    (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {f})))) hmem hnmem).1
  rwa [Ideal.map_span, Set.image_singleton]

/-- **Stacks [07PG](https://stacks.math.columbia.edu/tag/07PG)** (Lemma 15.49.4): if `R` is a
regular ring and some derivation `D` sends `f` to a unit of `R`, then `R[z] ⧸ (z ^ n - f)` is a
regular ring. -/
@[stacks 07PG]
theorem isRegularRing_quotient_X_pow_sub_of_derivation [IsRegularRing R] (D : Derivation S R R)
    (f : R) (hDf : IsUnit (D f)) (n : ℕ) :
    IsRegularRing (R[X] ⧸ Ideal.span {(X : R[X]) ^ n - C f}) := by
  refine isRegularRing_quotient_span_singleton_of_derivation D.polyLift _ ?_
  have hval : D.polyLift ((X : R[X]) ^ n - C f) = - C (D f) := by
    rw [map_sub, D.polyLift_X_pow, D.polyLift_C, zero_sub]
  rw [hval, map_neg]
  exact (((hDf.map (Polynomial.C : R →+* R[X])).map
    (Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n - C f})))).neg

/-- The Jacobian criterion run with `d/dX`: if `g'` is a unit modulo `g`, then `R[X] ⧸ (g)` is
regular over a regular ring `R`.  This is the form used for base change along a finite separable
field extension `K ⊆ K[X] ⧸ (g)`. -/
theorem isRegularRing_quotient_of_derivative_isUnit [IsRegularRing R] (g : R[X])
    (hg : IsUnit ((Ideal.Quotient.mk (Ideal.span {g})) (Polynomial.derivative g))) :
    IsRegularRing (R[X] ⧸ Ideal.span {g}) :=
  isRegularRing_quotient_span_singleton_of_derivation
    (Polynomial.derivative' (R := R)) g hg


/-- **Base change of a regular ring along a finite separable field extension**, in the concrete
form `L = K[X] ⧸ (g)` with `g` separable.  If `R` is a regular `K`-algebra then
`R ⊗_K L = R[X] ⧸ (g)` is regular.

This is the separable half of "geometric regularity", and it is exactly the Jacobian criterion
`isRegularRing_quotient_of_derivative_isUnit` run with `d/dX`: separability of `g` says `g` and
`g'` are coprime, so `g'` becomes a unit modulo `g` after any base change. -/
theorem isRegularRing_quotient_map_of_separable {K : Type v} {R : Type u} [Field K] [CommRing R]
    [IsRegularRing R] [Algebra K R] {g : K[X]} (hg : g.Separable) :
    IsRegularRing (R[X] ⧸ Ideal.span {g.map (algebraMap K R)}) := by
  refine isRegularRing_quotient_of_derivative_isUnit _ ?_
  obtain ⟨a, b, hab⟩ := hg
  have hab' : (a.map (algebraMap K R)) * (g.map (algebraMap K R)) +
      (b.map (algebraMap K R)) * (Polynomial.derivative (g.map (algebraMap K R))) = 1 := by
    rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hab, Polynomial.map_one]
  refine IsUnit.of_mul_eq_one
    ((Ideal.Quotient.mk (Ideal.span {g.map (algebraMap K R)})) (b.map (algebraMap K R))) ?_
  have h0 : (Ideal.Quotient.mk (Ideal.span {g.map (algebraMap K R)}))
      (g.map (algebraMap K R)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have := congrArg (Ideal.Quotient.mk (Ideal.span {g.map (algebraMap K R)})) hab'
  simp only [map_add, map_mul, map_one, h0, mul_zero, zero_add] at this
  rw [mul_comm]
  exact this

end DartLean
