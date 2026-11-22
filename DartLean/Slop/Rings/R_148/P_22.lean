module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Rings.R_158.Subsets
public import DartLean.Slop.Rings.R_148.NilpotentKernels
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

namespace R_148

theorem qPhi_iter (k : ℕ) (t : ℚ) :
    ((SkewPolynomial.φ : ℚ →+* ℚ) : ℚ → ℚ)^[k] t = t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, qPhi_apply, ih]

/-- `SkewPolynomial ℚ` (trivial twist) is commutative. -/
theorem skewPolynomial_rat_comm (f g : SkewPolynomial ℚ) : f * g = g * f := by
  refine SkewPolynomial.ext fun n => ?_
  have hphi := qPhi_iter
  rw [DartLean.SkewPolynomial.coeff_mul, DartLean.SkewPolynomial.coeff_mul]
  simp only [hphi]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun ij _ => mul_comm _ _

/-- **Elements of the Jacobson radical of `R_148` have zero augmentation**: if `x ∈ J(R)` then
`1 + Y x` has a left inverse, whose image under `aug` forces `aug x = 0` by degree. -/
theorem aug_eq_zero_of_mem_jacobson {x : SkewPolynomial R_158}
    (hx : x ∈ Ring.jacobson (SkewPolynomial R_158)) : aug x = 0 := by
  by_contra hf
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hx
  obtain ⟨z, hz⟩ := hx (SkewPolynomial.X)
  have hz' : z * (SkewPolynomial.X * x + 1) = 1 := by
    rw [Ideal.mem_bot, sub_eq_zero] at hz
    rw [mul_add, mul_one, ← mul_assoc]; exact hz
  have hmap := congrArg aug hz'
  rw [map_mul, map_add, map_mul, map_one] at hmap
  have hXx : aug SkewPolynomial.X = SkewPolynomial.X := by
    refine SkewPolynomial.ext fun q => ?_
    rw [coeff_aug]
    by_cases hq : q = 1
    · subst hq; simp [SkewPolynomial.coeff_X_one]
    · rw [SkewPolynomial.coeff_X_of_ne_one hq, SkewPolynomial.coeff_X_of_ne_one hq]; simp
  rw [hXx] at hmap
  set f := aug x with hfdef
  have hφ : Function.Injective (SkewPolynomial.φ : ℚ →+* ℚ) := qPhi_injective
  have hXf : (SkewPolynomial.X : SkewPolynomial ℚ) * f + 1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmap; exact zero_ne_one hmap
  have hz0 : aug z ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmap; exact zero_ne_one hmap
  have hdeg := DartLean.SkewPolynomial.natDegree_mul hφ hz0 hXf
  rw [hmap, DartLean.SkewPolynomial.natDegree_one] at hdeg
  have hcoeff := DartLean.SkewPolynomial.coeff_natDegree_add_mul
    (SkewPolynomial.X : SkewPolynomial ℚ) f
  rw [DartLean.SkewPolynomial.natDegree_X] at hcoeff
  have hlc : DartLean.SkewPolynomial.leadingCoeff f ≠ 0 :=
    DartLean.SkewPolynomial.leadingCoeff_ne_zero hf
  have hX1 : DartLean.SkewPolynomial.leadingCoeff (SkewPolynomial.X : SkewPolynomial ℚ) = 1 := by
    rw [DartLean.SkewPolynomial.leadingCoeff, DartLean.SkewPolynomial.natDegree_X]
    exact SkewPolynomial.coeff_X_one
  have hne : SkewPolynomial.coeff ((SkewPolynomial.X : SkewPolynomial ℚ) * f + 1)
      (1 + DartLean.SkewPolynomial.natDegree f) ≠ 0 := by
    rw [SkewPolynomial.coeff_add, hcoeff, hX1, one_mul, SkewPolynomial.coeff_one]
    split_ifs with h
    · omega
    · rw [add_zero, qPhi_iter]; exact hlc
  have := DartLean.SkewPolynomial.le_natDegree_of_ne_zero hne
  omega

theorem coeff_zero_eq_zero_of_mem_jacobson {x : SkewPolynomial R_158}
    (hx : x ∈ Ring.jacobson (SkewPolynomial R_158)) : SkewPolynomial.coeff x 0 = 0 := by
  have : RingHomSurjective (DartLean.SkewPolynomial.constantCoeffHom (R := R_158)) :=
    ⟨constantCoeffHom_surjective⟩
  have h := Ring.le_comap_jacobson (DartLean.SkewPolynomial.constantCoeffHom (R := R_158)) hx
  rw [Ideal.mem_comap, R_158_jacobson_eq, Ideal.mem_bot,
    DartLean.SkewPolynomial.constantCoeffHom_apply] at h
  exact h

end R_148

/-- **`RING_000148` has nil Jacobson radical** (`PROP_000022`). -/
@[dart_ring_property]
theorem P_22_R_148 : P_22 R_148 := fun _ hx =>
  R_148.isNilpotent_iff.mpr ⟨R_148.aug_eq_zero_of_mem_jacobson hx,
    R_148.coeff_zero_eq_zero_of_mem_jacobson hx⟩

end DartLean
