module

public import DartLean.Slop.Rings.R_186.Def
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DartLean

/-! # DART `RING_000187`: `M₂(R_186)`

`R_187 = M₂(R_186)` where `R_186 = (1 + I)⁻¹ℚ[a, b, c]`, `I = (a² - a + bc)`.

DART's name for it, *"Non lift/rad matrix ring over a lift/rad base ring"*, records the point:
`R_186` is lift/rad (`PROP_000026`) while `M₂(R_186)` is not.  The witness is
`e = !![a, b; c, 1 - a]`: modulo `J(R_186) = I·R_186` one has `a² + bc = a`, so `ē` is an
idempotent of `M₂(R_186)/J(M₂(R_186)) = M₂(R_186/J(R_186))` which does not lift.

DART's recorded subsets for this ring are the left/right singular ideals and the left/right
socles, all `{0}`; none of those has a `DartLean/Ring.lean` helper, and all four are *derived*
entries in DART ("ring is nonsingular" / "ring is not nonzero socle"), so they are not restated
here. -/

/-- DART `RING_000187`: `M₂(R_186)`. -/
@[implicit_reducible]
def R_187 := Matrix (Fin 2) (Fin 2) R_186

noncomputable instance : Ring R_187 :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) R_186))

instance : Nontrivial R_187 :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) R_186))

instance : Countable R_187 :=
  inferInstanceAs (Countable (Fin 2 → Fin 2 → R_186))

/-- The matrix unit `e₀₁`, used as the witness both for noncommutativity and for
non-reducedness. -/
noncomputable def R_187_e01 : R_187 := !![0, 1; 0, 0]

/-- The diagonal idempotent `e₀₀`. -/
noncomputable def R_187_e00 : R_187 := !![1, 0; 0, 0]

theorem R_187_e01_sq : R_187_e01 * R_187_e01 = 0 := by
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R_186) * !![0, 1; 0, 0]
      = (0 : Matrix (Fin 2) (Fin 2) R_186)
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem R_187_e01_ne_zero : R_187_e01 ≠ 0 := by
  intro h
  have h' : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R_186) = 0 := h
  have := congrFun (congrFun h' 0) 1
  simp at this

theorem R_187_not_forall_mul_comm : ¬ ∀ p q : R_187, p * q = q * p := by
  intro h
  have h01 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_186) * !![0, 1; 0, 0]
      = !![0, 1; 0, 0] * !![1, 0; 0, 0] := h R_187_e00 R_187_e01
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h01
  have := congrFun (congrFun h01 0) 1
  simp at this

attribute [dart_ring] R_187

end DartLean
