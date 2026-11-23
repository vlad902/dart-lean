module

public import DartLean.Slop.RingProperties.P_155.TrivSqZeroExt
public import DartLean.Slop.Rings.R_23.Def

@[expose] public section

namespace DartLean

/-- **`RING_000023 = 𝔽₂[x, y]/(x, y)²` is Armendariz** (`PROP_000155`): it is isomorphic to the
trivial extension `𝔽₂ ⋉ 𝔽₂²` (`R_23_ringEquivTSZ`), which is Armendariz
(`P_155_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_155_R_23 : P_155 R_23 :=
  P_155.well_defined R_23_ringEquivTSZ.symm P_155_trivSqZeroExt

end DartLean
