module

public import DartLean.Slop.Rings.R_120.MaxRingDivisible
public import DartLean.Slop.Rings.R_163.P_27

@[expose] public section

namespace DartLean

open Polynomial

/-- The fraction field of `𝔽₂[t]` has no maximal `𝔽₂[t]`-submodule (the same
proof as over `ℚ`, verbatim over `𝔽₂`). -/
theorem not_exists_isCoatom_fractionRing_polynomial_zmod2 :
    ¬ ∃ N : Submodule (ZMod 2)[X] (FractionRing (ZMod 2)[X]), IsCoatom N := by
  refine not_exists_isCoatom_of_divisible (X : (ZMod 2)[X]) Polynomial.X_ne_zero
    Polynomial.not_isUnit_X ?_
  intro a ha m
  have hu : algebraMap (ZMod 2)[X] (FractionRing (ZMod 2)[X]) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (FractionRing (ZMod 2)[X]))).mpr ha
  refine ⟨(algebraMap (ZMod 2)[X] (FractionRing (ZMod 2)[X]) a)⁻¹ * m, ?_⟩
  rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-- **`RING_000163` is not a left max ring** (`PROP_000148`): it surjects onto `𝔽₂[t]`
(`a₀ ↦ t`, everything else `↦ 0`), and `𝔽₂(t)` pulled back has no maximal submodule. -/
@[dart_ring_property]
theorem not_P_148_left_R_163 : ¬ P_148.left R_163 :=
  not_P_148_left_of_surjective toPoly163.toRingHom toPoly163_surjective
    (FractionRing (ZMod 2)[X]) not_exists_isCoatom_fractionRing_polynomial_zmod2

end DartLean
