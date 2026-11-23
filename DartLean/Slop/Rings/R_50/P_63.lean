module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Rings.R_50.Struct

@[expose] public section

namespace DartLean

/-- **`PROP_000063` (Artinian) for `RING_000050`**, on the left (DART: *"has finite `ℝ`
dimension"*).  `R_50` is a Noetherian ring of Krull dimension `0`, hence
Artinian by Hopkins–Levitzki. -/
@[dart_ring_property]
theorem P_63_left_R_50 : P_63.left R_50 := (inferInstance : IsArtinianRing R_50)

end DartLean
