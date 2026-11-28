module

public import DartLean.Slop.RingTheorems.T_101465
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.RingTheorems.T_189
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

namespace DartLean

/-! # A semiprime linearly compact ring with nil Jacobson radical is semisimple

The Jacobson radical vanishes by the nil left ideal criterion. Linear compactness
makes the quotient by the Jacobson radical semisimple.
-/

universe u

variable {R : Type u} [Ring R]

/-- A semiprime left linearly compact ring with nil Jacobson radical is semisimple. -/
theorem T_101466_left : P_11 R ∧ P_170.left R ∧ P_22 R → P_5 R := by
  rintro ⟨hR, hLC, hnil⟩
  have hJ := LinearCompactNil.eq_bot_of_nil_leftIdeal hLC hR (Ring.jacobson R) hnil
  exact T_189.mpr ⟨p24_of_isLinearlyCompact hLC, hJ⟩

/-- A semiprime right linearly compact ring with nil Jacobson radical is semisimple. -/
@[dart_ring_theorem]
theorem T_101466 : P_11 R ∧ P_170.right R ∧ P_22 R → P_5 R :=
  fun ⟨hR, hLC, hnil⟩ =>
    (P_5.symmetric_iff' R).mpr (T_101466_left (R := Rᵐᵒᵖ) ⟨P_11.symmetric hR, hLC, P_22.symmetric hnil⟩)

end DartLean
