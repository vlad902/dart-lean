module

public import DartLean.Slop.Rings.R_169.Def
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DartLean

/-! # DART `RING_000204`: Kerr's non-Goldie matrix ring `M₂(R_169)`

Source: J. W. Kerr, *An example of a Goldie ring whose matrix ring is not Goldie*,
J. Algebra **61** (1979) 590–592 (`CITE_000587`).  `R_169` is a commutative Goldie ring; the
content of Kerr's paper is that `M₂(R_169)` fails ACC on annihilators (`PROP_000089`) on both
sides, hence is not Goldie — so "Goldie" is not a Morita invariant.

DART records no subsets for this ring.  Its directly-input facts are `PROP_000001`
(commutative, **false**), `PROP_000033` (NI, **false**), `PROP_000040` (Abelian, **false**) and
`PROP_000089` (ACC annihilator, **false** on *both* sides — the only fact here that is input on
both sides, and the point of the example). -/

/-- DART `RING_000204`: `M₂(R_169)`. -/
@[implicit_reducible]
noncomputable def R_204 := Matrix (Fin 2) (Fin 2) R_169

noncomputable instance : Ring R_204 :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) R_169))

instance : Nontrivial R_204 :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) R_169))

instance : Countable R_204 :=
  inferInstanceAs (Countable (Fin 2 → Fin 2 → R_169))

/-- The matrix unit `e₀₁`; nilpotent, and the witness for non-commutativity. -/
noncomputable def R_204_e01 : R_204 := !![0, 1; 0, 0]

/-- The matrix unit `e₁₀`; nilpotent, and `e₀₁ + e₁₀` is not. -/
noncomputable def R_204_e10 : R_204 := !![0, 0; 1, 0]

/-- The diagonal idempotent `e₀₀`, a non-central idempotent. -/
noncomputable def R_204_e00 : R_204 := !![1, 0; 0, 0]

theorem R_204_e01_sq : R_204_e01 * R_204_e01 = 0 := by
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) * !![0, 1; 0, 0]
      = (0 : Matrix (Fin 2) (Fin 2) R_169)
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem R_204_e01_ne_zero : R_204_e01 ≠ 0 := by
  intro h
  have h' : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) = 0 := h
  have := congrFun (congrFun h' 0) 1
  simp at this

theorem R_204_not_forall_mul_comm : ¬ ∀ p q : R_204, p * q = q * p := by
  intro h
  have h01 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_169) * !![0, 1; 0, 0]
      = !![0, 1; 0, 0] * !![1, 0; 0, 0] := h R_204_e00 R_204_e01
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h01
  have := congrFun (congrFun h01 0) 1
  simp at this

attribute [dart_ring] R_204

end DartLean
