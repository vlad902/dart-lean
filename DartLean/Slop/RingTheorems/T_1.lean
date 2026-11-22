module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_84.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000001`: "ring is commutative ===> ring is duo on the left and right".

`P_1` (commutative) is a `SymmetricRingProperty`; `P_84` ("duo") is a plain `RingProperty`, so
following this repo's left-handed convention we state the conclusion as `P_84.left R`, i.e. every
left ideal of `R` is two-sided. DART's "on the left and right" is covered because the statement is
generic in `R`: instantiating at `R := Sᵐᵒᵖ` (which is commutative whenever `S` is) yields
`P_84.right S` for free.

The proof is immediate: for `a ∈ I` and `b : R`, `a * b = b * a = b • a ∈ I` by `Submodule.smul_mem`. -/
@[dart_ring_theorem]
theorem T_1 : P_1 R → P_84.left R ∧ P_84.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_1, P_84]
  intro h I
  exact ⟨fun b ha ↦ mul_comm' b _ ▸ I.smul_mem b ha⟩

end DartLean
