module

public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Radicals.Amitsur
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Rings.R_22.NormalForm

@[expose] public section

namespace DartLean

/-- `J(ℤ[X]) = 0` (Amitsur, `jacobson_polynomial_eq_bot`, over the semiprimitive base `ℤ`). -/
theorem R_22_jacobson_polynomial_int_eq_bot : Ring.jacobson (Polynomial ℤ) = ⊥ :=
  Amitsur.jacobson_polynomial_eq_bot jacobson_int_eq_bot

/-- Every element of `J(R_22)` is killed by `π : R_22 ↠ ℤ[x]`, hence lies in `ℤ[x]·y`. -/
theorem R_22_pi_eq_zero_of_mem_jacobson {z : R_22} (hz : z ∈ Ring.jacobson R_22) :
    R_22.pi z = 0 := by
  have : RingHomSurjective R_22.pi := ⟨R_22.pi_surjective⟩
  have h := Ring.le_comap_jacobson R_22.pi hz
  rwa [Ideal.mem_comap, R_22_jacobson_polynomial_int_eq_bot, Ideal.mem_bot] at h

/-- **DART's `PROP_000021` (nilpotent radical) for `RING_000022`**, `ℤ⟨x,y⟩/(y², yx)`.

DART's reason, verbatim: *"Radical is `ℤ[x]y`, which has square zero."*  `J(R_22)` is contained
in `ker π = ℤ[x]·y` (`R_22.eq_evalx_mul_y_of_pi_eq_zero`, from the normal form
`p(x) + q(x)·y`), and that ideal squares to zero because `y·x = y·y = 0`. -/
@[dart_ring_property]
theorem P_21_R_22 : P_21 R_22 :=
  RadicalShape.P_21_of_mul_eq_zero fun _ hx _ hy =>
    R_22.mul_eq_zero_of_pi_eq_zero (R_22_pi_eq_zero_of_mem_jacobson hx)
      (R_22_pi_eq_zero_of_mem_jacobson hy)

end DartLean
