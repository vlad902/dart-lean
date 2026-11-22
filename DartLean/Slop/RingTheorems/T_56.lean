module

public import DartLean.RingProperties.P_69.Def
public import DartLean.RingProperties.P_8.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000056`: a ring is an Ore domain iff it is an Ore ring and a domain.

`P_69` ("Ore domain") is formalized as the conjunction `IsDomain R ∧
Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`, whose two conjuncts are exactly `P_8`
("domain") and `P_94` ("Ore ring"), so the equivalence is definitional up to reassociating the
conjunction into DART's stated order. -/
@[dart_ring_theorem]
theorem T_56 : P_69.left R ↔ P_94.left R ∧ P_8 R := by
  dsimp [P_8, P_69, P_94]
  exact and_comm

end DartLean
