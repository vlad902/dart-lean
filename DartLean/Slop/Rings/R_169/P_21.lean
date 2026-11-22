module

public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Rings.R_169.Structure

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-- **`J(R_169) ⊆ ℚγ`**: for `x ∈ J`, `1 + x b₀` is a unit, so `F(x)·x₀ + 1` is a nonzero
constant of `D`, forcing `F x = 0`. -/
theorem mem_span_γ_of_mem_jacobson {x : R_169} (hx : x ∈ Ring.jacobson R_169) :
    x ∈ Ideal.span ({γ_R169} : Set R_169) := by
  rw [Ring.mem_jacobson_iff] at hx
  have hu := (hx (π_169 (X (.b 0)))).map F
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  rw [map_add, map_mul, F_b, map_one] at hc
  have h2 : X (VarD169.x 0) * F x = C (c - 1) := by
    rw [map_sub, ← hc, C_1]; ring
  rw [← F_eq_zero_iff]
  exact X_mul_eq_C h2

end R_169

/-- **`RING_000169` has nilpotent Jacobson radical** (`PROP_000021`): `J ⊆ ℚγ` and
`(ℚγ)² = 0`. -/
@[dart_ring_property]
theorem P_21_R_169 : P_21 R_169 :=
  RadicalShape.P_21_of_mul_eq_zero fun _ hx _ hy =>
    R_169.mul_eq_zero_of_mem_span (R_169.mem_span_γ_of_mem_jacobson hx)
      (R_169.mem_span_γ_of_mem_jacobson hy)

end DartLean
