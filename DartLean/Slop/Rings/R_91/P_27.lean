module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_91.P_114

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000091 = ℝ[x, y]/(x² + y² − 1)` does not have stable range 1 (`PROP_000027`)

Work in the presentation `S = ℝ[y][x]/(x² + y² − 1)` (`R_91_equivS`), where every element is
uniquely `a + b·x` with `a, b ∈ ℝ[y]` and the units are the nonzero real constants
(`R_91_isUnit`, via the norm `a² + b²(y² − 1)`, whose two leading coefficients are squares and
cannot cancel over `ℝ`).  The unimodular relation `(1 − y)(1 + y) + y² = 1` gives the witness
`a = 1 + y`, `b = y²`: for `r = p + q·x`, the `ℝ[y]`-part of `a + r b` is `1 + y + p y²`, whose
`y`-coefficient is `1`, so it is never a constant. -/

namespace R_91

theorem not_isUnit (r : S_91) :
    ¬ IsUnit (ι_91 (1 + X) + r * ι_91 (X ^ 2)) := by
  intro hu
  obtain ⟨p, q, rfl⟩ := R_91_rep r
  have heq : ι_91 (1 + X) + (ι_91 p + ι_91 q * α_91) * ι_91 (X ^ 2)
      = ι_91 (1 + X + p * X ^ 2) + ι_91 (q * X ^ 2) * α_91 := by
    simp only [map_add, map_mul]; ring
  rw [heq] at hu
  obtain ⟨k, -, hk⟩ := R_91_isUnit hu
  have hk' : ι_91 (1 + X + p * X ^ 2) + ι_91 (q * X ^ 2) * α_91
      = ι_91 (C k) + ι_91 0 * α_91 := by rw [hk]; simp
  have h1 := congrArg (fun f : Polynomial ℝ => f.coeff 1) (R_91_rep_unique hk').1
  simp only [coeff_add, coeff_one, coeff_X_one, coeff_mul_X_pow', coeff_C] at h1
  norm_num at h1

theorem not_P_27_S : ¬ IsStableRange1 S_91 :=
  StableRangeRefute.not_isStableRange1_of_witness (ι_91 (1 + X)) (ι_91 (X ^ 2)) (ι_91 (1 - X))
    (by rw [← map_mul, ← map_add, ← map_one ι_91]; congr 1; ring) not_isUnit

end R_91

/-- **`RING_000091` lacks stable range 1** (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_91 : ¬ P_27 R_91 := fun h =>
  R_91.not_P_27_S (P_27.well_defined R_91_equivS h)

end DartLean
