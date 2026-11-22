module

public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Radicals.Amitsur
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Rings.R_134.NormalForm
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace DartLean

/-- `J(𝔽₂[X]) = 0` (Amitsur, over the semiprimitive base `𝔽₂`). -/
theorem R_134_jacobson_polynomial_eq_bot : Ring.jacobson (Polynomial (ZMod 2)) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Amitsur.jacobson_polynomial_eq_bot (jacobson_eq_bot_of_divisionRing (ZMod 2))

/-- Every element of `J(R_134)` dies in `𝔽₂[c]`, hence lies in `N = 𝔽₂a ⊕ 𝔽₂b`. -/
theorem R_134_toPoly_eq_zero_of_mem_jacobson {z : R_134} (hz : z ∈ Ring.jacobson R_134) :
    R_134.toPoly z = 0 := by
  have : RingHomSurjective R_134.toPoly := ⟨R_134.toPoly_surjective⟩
  have h := Ring.le_comap_jacobson R_134.toPoly hz
  rwa [Ideal.mem_comap, R_134_jacobson_polynomial_eq_bot, Ideal.mem_bot] at h

/-- **DART's `PROP_000021` (nilpotent radical) for `RING_000134`**, Nielsen's right-UGP,
not-left-UGP ring.

DART's reason, verbatim: *"The radical `(a,b)` squares to zero."*  From the normal form
`p(c) + αa + βb` (`R_134.exists_normalForm`), the kernel of `R_134 ↠ 𝔽₂[c]` is exactly
`N = 𝔽₂a ⊕ 𝔽₂b`, `J(R_134) ⊆ N` because `𝔽₂[X]` is semiprimitive, and `N² = 0`. -/
@[dart_ring_property]
theorem P_21_R_134 : P_21 R_134 :=
  RadicalShape.P_21_of_mul_eq_zero fun _ hx _ hy =>
    R_134.mul_eq_zero_of_toPoly_eq_zero (R_134_toPoly_eq_zero_of_mem_jacobson hx)
      (R_134_toPoly_eq_zero_of_mem_jacobson hy)

end DartLean
