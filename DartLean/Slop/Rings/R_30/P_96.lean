module

public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Triangular.TriangularExtra

@[expose] public section

namespace DartLean

/-! **`RING_000030` is quasi-duo on both sides (`PROP_000096`).**  DART's reason on both cells is
*"`R/J(R)` is commutative"*, which for a triangular ring with commutative corners is
`Triangular.commutator_mem_jacobson`; the two halves are `Triangular.P_96` and
`Triangular.P_96_op`. -/

/-- `PROP_000096` for `RING_000030`, **left** — see the note above. -/
@[dart_ring_property]
theorem P_96_left_R_30 : P_96.left R_30 := Triangular.P_96 (A := ℤ) (B := ZMod 2) (N := R_30N) mul_comm mul_comm

/-- `PROP_000096` for `RING_000030`, **right** — see the note above. -/
@[dart_ring_property]
theorem P_96_right_R_30 : P_96.right R_30 := Triangular.P_96_op (A := ℤ) (B := ZMod 2) (N := R_30N) mul_comm mul_comm

end DartLean
