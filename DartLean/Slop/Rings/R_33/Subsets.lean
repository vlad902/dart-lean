module

public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Rings.R_33.P_6
public import DartLean.Ring
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

open Cardinal Polynomial

namespace DartLean

/-- DART records the Jacobson radical of `RING_000033` (the algebraic integers) as `{0}`
(`SUBSET_000001`, a *directly input* fact). This is exactly `P_6_R_33`. -/
@[dart_ring_fact]
theorem R_33_jacobson_eq : Ring.jacobson R_33 = ⊥ := P_6_R_33

/-- If the constant coefficient `a₀` of the minimal polynomial of an integral element `x` is a
unit, then `x` is a unit: from `x * q(x) + a₀ = 0` (with `q = (minpoly R x).divX`),
`x * (-a₀⁻¹ q(x)) = 1`. -/
theorem isUnit_of_isUnit_minpoly_coeff_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {x : S} (h : IsUnit ((minpoly R x).coeff 0)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h
  have key := congrArg (aeval x) (X_mul_divX_add (minpoly R x))
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, ← hu] at key
  refine IsUnit.of_mul_eq_one (-(algebraMap R S (↑u⁻¹ : R) * aeval x (minpoly R x).divX)) ?_
  have h1 : algebraMap R S (↑u⁻¹ : R) * algebraMap R S (u : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  linear_combination (-(algebraMap R S (↑u⁻¹ : R))) * key + h1

/-- Over an integrally closed domain `R`, if `x` is integral with inverse `y` also integral (in an
`R`-torsion-free domain `S`), the constant coefficient of `minpoly R x` is a unit. Proof: the
reversed polynomials give `minpoly R y ∣ (minpoly R x).reverse` and
`minpoly R x ∣ (minpoly R y).reverse`, so both minimal polynomials have the same degree `d` and
`(minpoly R x).reverse = minpoly R y * C c`; comparing coefficients `0` and `d` gives
`1 = (minpoly R y).coeff 0 * c` and `(minpoly R x).coeff 0 = c`. -/
theorem isUnit_minpoly_coeff_zero_of_mul_eq_one {R S : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    {x y : S} (hxy : x * y = 1) (hxi : IsIntegral R x) (hyi : IsIntegral R y) :
    IsUnit ((minpoly R x).coeff 0) := by
  have hyx : y * x = 1 := by rw [mul_comm]; exact hxy
  set p := minpoly R x with hp
  set q := minpoly R y with hq
  have hp0 : aeval y p.reverse = 0 := by
    let _ : Invertible x := ⟨y, hyx, hxy⟩
    rw [aeval_def]
    have hm : eval₂ (algebraMap R S) x p = 0 := by rw [← aeval_def]; exact minpoly.aeval R x
    exact (eval₂_reverse_eq_zero_iff (algebraMap R S) x p).2 hm
  have hq0 : aeval x q.reverse = 0 := by
    let _ : Invertible y := ⟨x, hxy, hyx⟩
    rw [aeval_def]
    have hm : eval₂ (algebraMap R S) y q = 0 := by rw [← aeval_def]; exact minpoly.aeval R y
    exact (eval₂_reverse_eq_zero_iff (algebraMap R S) y q).2 hm
  have h1 : q ∣ p.reverse := minpoly.isIntegrallyClosed_dvd hyi hp0
  have h2 : p ∣ q.reverse := minpoly.isIntegrallyClosed_dvd hxi hq0
  have hpne : p.reverse ≠ 0 := by rw [Ne, reverse_eq_zero]; exact minpoly.ne_zero hxi
  have hqne : q.reverse ≠ 0 := by rw [Ne, reverse_eq_zero]; exact minpoly.ne_zero hyi
  have hd1 := natDegree_le_of_dvd h1 hpne
  have hd2 := natDegree_le_of_dvd h2 hqne
  have hd3 := reverse_natDegree_le p
  have hd4 := reverse_natDegree_le q
  have hde : q.natDegree = p.natDegree := by omega
  obtain ⟨r, hr⟩ := h1
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hpne hr
  have hrdeg : r.natDegree = 0 := by
    have := congrArg natDegree hr
    have hqz : q ≠ 0 := minpoly.ne_zero hyi
    rw [natDegree_mul hqz hr0] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hrdeg] at hr
  have hpm : p.Monic := minpoly.monic hxi
  have hqm : q.Monic := minpoly.monic hyi
  have hc0 := congrArg (fun f : R[X] => f.coeff 0) hr
  have hcd := congrArg (fun f : R[X] => f.coeff p.natDegree) hr
  simp only [coeff_mul_C, coeff_zero_reverse, hpm.leadingCoeff] at hc0
  simp only [coeff_mul_C, coeff_reverse, revAt_le le_rfl, Nat.sub_self] at hcd
  rw [← hde, ← leadingCoeff, hqm.leadingCoeff, one_mul] at hcd
  rw [hcd]
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hc0.symm)

/-- An algebraic integer `x` is a unit iff the constant coefficient of its (monic, integer)
minimal polynomial over `ℤ` is `±1`, i.e. a unit of `ℤ`. (Equivalently, `x` has norm `±1` in
`ℚ(x)`; `x = 0` is excluded automatically since `minpoly ℤ 0 = X`.) -/
theorem R_33_mem_units_iff (x : R_33) :
    x ∈ units R_33 ↔ IsUnit ((minpoly ℤ ((x : integralClosure ℤ ℂ) : ℂ)).coeff 0) := by
  have hmin : minpoly ℤ ((x : integralClosure ℤ ℂ) : ℂ) = minpoly ℤ (x : integralClosure ℤ ℂ) :=
    minpoly.algebraMap_eq (B' := ℂ) R_33_val_injective x
  rw [hmin]
  change IsUnit (x : integralClosure ℤ ℂ) ↔ _
  refine ⟨fun hx => ?_, isUnit_of_isUnit_minpoly_coeff_zero⟩
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  exact isUnit_minpoly_coeff_zero_of_mul_eq_one hy (Algebra.IsIntegral.isIntegral _)
    (Algebra.IsIntegral.isIntegral _)

/-- `units R_33`: the algebraic integers whose minimal polynomial over `ℤ` has constant
coefficient `±1` (`R_33_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_33_units_eq :
    (units R_33 : Set R_33) =
      {x : R_33 | IsUnit ((minpoly ℤ ((x : integralClosure ℤ ℂ) : ℂ)).coeff 0)} :=
  Set.ext fun y => R_33_mem_units_iff (x := y)

end DartLean
