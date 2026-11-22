module

public import DartLean.Slop.Rings.R_59.MonoidAlgebraLengthACCP
public import DartLean.Slop.Framework.StarChirality
public import DartLean.Slop.Rings.R_59.P_163

@[expose] public section

namespace DartLean

theorem M_59.length_nf59_mul (m n : M_59) :
    (nf59 (m * n)).length = (nf59 m).length + (nf59 n).length := by
  rw [nf59_mul, R_59.length_mulN]

theorem M_59.eq_one_of_length_nf59 (m : M_59) (h : (nf59 m).length = 0) : m = 1 :=
  nf59_injective (by rw [List.eq_nil_of_length_eq_zero h, nf59_one])

/-- **`RING_000059` has ACC on principal left ideals** (`PROP_000088`): a graded domain whose
degree-`0` part is `ℚ` (`R_59.P_88_left`, with Malcev's unique products). -/
@[dart_ring_property]
theorem P_88_left_R_59 : P_88.left R_59 :=
  R_59.P_88_left (k := ℚ) (A := M_59) (fun m => (nf59 m).length)
    M_59.length_nf59_mul M_59.eq_one_of_length_nf59

/-- **`RING_000059` has ACC on principal right ideals** (`PROP_000088`), via the involution. -/
@[dart_ring_property]
theorem P_88_right_R_59 : P_88.right R_59 :=
  RingProperty.right_of_starRing R_59.Inv.starRing P_88_left_R_59

end DartLean
