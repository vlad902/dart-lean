module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_75.Def


@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000024`: "ring is semisimple ⟹ ring is V ring on the left and right".

`P_5` is `IsSemisimpleRing`, `P_75` is the (left) V-ring condition "the Jacobson radical of every
module is zero", spelled as `sInf {N : Submodule R M | IsCoatom N} = ⊥` (definitionally
`Module.jacobson R M = ⊥`).

Over a semisimple ring *every* module is semisimple
(`IsSemisimpleRing.isSemisimpleModule`), and a semisimple module has zero Jacobson radical
(`IsSemisimpleModule.jacobson_eq_bot`), so the conclusion is immediate. -/
@[dart_ring_theorem]
theorem T_24 : P_5 R → P_75.left R ∧ P_75.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_5, P_75]
  intro h M _ _
  have : IsSemisimpleRing R := h
  exact IsSemisimpleModule.jacobson_eq_bot R M

end DartLean
