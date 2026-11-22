module

public import DartLean.Slop.Rings.R_23.ArmendarizTrivSqZero
public import DartLean.Slop.Rings.R_23.Def
public import DartLean.Slop.Rings.R_100155.TwistedTrivialExtensionWitness

@[expose] public section

namespace DartLean

/-- **`RING_000023 = 𝔽₂[x, y]/(x, y)²` is Armendariz** (`PROP_000155`): it embeds in the trivial
extension `𝔽₂ ⋉ 𝔽₂²` (`toT_23`), which is Armendariz (`R_23.P_155_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_155_R_23 : P_155 R_23 :=
  R_23.P_155_of_injective' toT_23 DartLean.R_100155.toT_23_injective R_23.P_155_trivSqZeroExt

end DartLean
