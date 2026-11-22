module

public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Triangular.TriangularCommCorners

@[expose] public section

namespace DartLean

/-- **`RING_000030` is a PI ring (`PROP_000051`).**  DART's reason: *"satisfies `(xy - yx)²`"* —
which is `Triangular.P_51` for a triangular ring with commutative corners. -/
@[dart_ring_property]
theorem P_51_R_30 : P_51 R_30 :=
  Triangular.P_51 (A := ℤ) (B := ZMod 2) (N := R_30N) mul_comm mul_comm

end DartLean
