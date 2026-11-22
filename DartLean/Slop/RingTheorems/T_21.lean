module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_7.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000021`: "ring is semisimple ===> ring is Baer".

`IsSemisimpleRing R` is by definition `ComplementedLattice (Ideal R)`, so *every* left ideal —
in particular every left annihilator `leftAnnihilator X` — is a direct summand of `R`. -/
@[dart_ring_theorem]
theorem T_21 : P_5 R → P_7 R := by
  dsimp [P_5, P_7]
  intro _ X
  exact exists_isCompl (leftAnnihilator X)

end DartLean
