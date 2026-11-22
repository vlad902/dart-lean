module

public import DartLean.Slop.PI.PIStandardIdentity
public import DartLean.Slop.Rings.R_12.Def

@[expose] public section

namespace DartLean

/-- **`PROP_000051` (polynomial identity) holds for `RING_000012`**: `Mₙ(ℚ)` satisfies the
standard identity `s_{n²+1}` (Amitsur–Levitzki's sharper `s_{2n}` is not needed), being spanned by
its `n²` matrix units over the commutative base `ℚ` (`P51.P_51_matrix`). `P_51` is a
`SymmetricRingProperty`, so this covers both recorded sides. -/
@[dart_ring_property]
theorem P_51_R_12 (prm : R_12.Param) : P_51 (R_12 prm) := P51.P_51_matrix ℚ prm.n

end DartLean
