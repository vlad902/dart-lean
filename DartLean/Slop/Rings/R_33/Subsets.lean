module

public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Rings.R_33.P_6
public import DartLean.Ring

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_33_zeroDivisors_eq : zeroDivisors R_33 = {0} := by
  dsimp [zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_33_idempotents_eq : idempotents R_33 = {0, 1} := by
  dsimp [idempotents]
  ext x
  simp [IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_33_nilpotents_eq : nilpotents R_33 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

/-- DART records the Jacobson radical of `RING_000033` (the algebraic integers) as `{0}`
(`SUBSET_000001`, a *directly input* fact). This is exactly `P_6_R_33`. -/
@[dart_ring_fact]
theorem R_33_jacobson_eq : Ring.jacobson R_33 = ⊥ := P_6_R_33

/-- An algebraic integer is a unit iff it is nonzero and its inverse is again an algebraic
integer. -/
theorem R_33_mem_units_iff (x : R_33) :
    x ∈ units R_33 ↔ ((x : integralClosure ℤ ℂ) : ℂ) ≠ 0 ∧
      IsIntegral ℤ ((x : integralClosure ℤ ℂ) : ℂ)⁻¹ := by
  change IsUnit (x : integralClosure ℤ ℂ) ↔ _
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have hy' : ((x : integralClosure ℤ ℂ) : ℂ) * (y : ℂ) = 1 := by
      rw [← Subalgebra.coe_mul, hy, Subalgebra.coe_one]
    refine ⟨left_ne_zero_of_mul_eq_one hy', ?_⟩
    rw [inv_eq_of_mul_eq_one_right hy']
    exact y.property
  · rintro ⟨h0, hi⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_one]
    exact mul_inv_cancel₀ h0

/-- `units R_33` as a set (`R_33_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_33_units_eq :
    (units R_33 : Set R_33) =
      {x : R_33 | ((x : integralClosure ℤ ℂ) : ℂ) ≠ 0 ∧ IsIntegral ℤ
        ((x : integralClosure ℤ ℂ) : ℂ)⁻¹} :=
  Set.ext fun y => R_33_mem_units_iff (x := y)

end DartLean
