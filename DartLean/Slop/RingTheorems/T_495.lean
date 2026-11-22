module

public import DartLean.RingProperties.P_160.Def
public import DartLean.Slop.RingProperties.P_161.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000495`: "ring is complete discrete valuation ring ===> ring is discrete
valuation ring".

Both `P_161` and `P_160` are built with `SymmetricRingProperty.ofCommRingProperty`, and
`P_161`'s predicate is literally `P_160`'s together with the extra adic-completeness clause,
so the rule is the projection that forgets completeness. -/
@[dart_ring_theorem]
theorem T_495 : P_161 R → P_160 R := by
  dsimp [P_160, P_161]
  rintro ⟨hcomm, hdom, hdvr, -⟩
  exact ⟨hcomm, hdom, hdvr⟩

end DartLean
