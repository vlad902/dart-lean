module

public import DartLean.Slop.RingTheorems.T_100214

@[expose] public section

universe u

namespace DartLean

/-! # `T_100215` — a semiprime PI ring is left CS iff it is Baer

**Citation** (`T_100215/CITE.yaml`): G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions
of Rings and Modules*, Birkhäuser (2013), Corollary 3.3.5: a semiprime PI ring is left extending
(= left CS) iff it is Baer.

**Statement vs. entry.**  Same as the entry.  It is the left-handed core
`P_110_left_iff_P_7_of_P_11_of_P_51` of `T_100214` (T_100214 is its mirror).

**Status:** proved (via `DartLean.PIRowen.isLeftCononsingular`, Martindale 1973, Thm 3).
-/

variable {R : Type u} [Ring R]

/-- The forward half of **T_100215**: a semiprime PI left CS ring is Baer. -/
theorem T_100215_forward (h11 : P_11 R) (h51 : P_51 R) (h110 : P_110.left R) : P_7 R :=
  P_7_of_P_110_left_of_P_73_left h110 (T_100188 ⟨h11, h51⟩)

/-- **T_100215** (Birkenmeier–Park–Rizvi, Cor. 3.3.5): a semiprime PI ring is left CS iff it is
Baer. -/
@[dart_ring_theorem]
theorem T_100215 :
    P_11 R ∧ P_51 R ∧ P_110.left R ↔ P_11 R ∧ P_51 R ∧ P_7 R :=
  and_congr_right_iff.mpr fun h11 => and_congr_right_iff.mpr fun h51 => P_110_left_iff_P_7_of_P_11_of_P_51 h11 h51

end DartLean
