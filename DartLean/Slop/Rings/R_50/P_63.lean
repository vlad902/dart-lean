module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Rings.R_50.Struct

@[expose] public section

namespace DartLean

/-- **`PROP_000063` (Artinian) for `RING_000050`**, on the left (DART: *"has finite `ℝ`
dimension"*).  `R_50` is a Noetherian ring of Krull dimension `0` (`R_50_krullDim_eq`), hence
Artinian by Hopkins–Levitzki. -/
@[dart_ring_property]
theorem P_63_left_R_50 : P_63.left R_50 := (inferInstance : IsArtinianRing R_50)

/-- **`PROP_000063` (Artinian) for `RING_000050`**, on the right; being commutative it is
Artinian on the right as well. -/
@[dart_ring_property]
theorem P_63_right_R_50 : P_63.right R_50 :=
  P_63.well_defined (RingEquiv.toOpposite R_50) P_63_left_R_50

end DartLean
