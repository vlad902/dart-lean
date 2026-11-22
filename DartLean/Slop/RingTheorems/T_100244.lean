module

public import DartLean.Slop.RingTheorems.T_100282
public import DartLean.Slop.RingTheorems.T_111

@[expose] public section

universe u

namespace DartLean

/-! # `T_100244` — left duo + right Bezout ⟹ distributive on both sides

**Citation** (`T_100244/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 7.53(4) and its proof.

**Generalization.**  The proof's last step holds on its own: `T_100244_gen` (`LOG_2.yaml`) is
*left duo ∧ right distributive ⟹ left distributive* (under left duo the left ideals are
two-sided, and two-sided ideals have the same meets and joins in both one-sided lattices).  With
`LOG_111` (left duo ⟹ left quasi-duo) and `T_100282` it derives the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100244, generalization** (DaRT side codes `2, 3 ⟹ 2`). -/
@[dart_ring_theorem]
theorem T_100244 : P_84.left R ∧ P_104.right R → P_104.left R := fun h =>
  DistributiveQuasiDuo.P_104_left_of_P_84_left_of_P_104_right h.1 h.2

/-- **T_100244** (DaRT side codes `2, 3 ⟹ 1`): left duo ∧ right Bezout ⟹ distributive on both
sides. -/
theorem T_100244_bezout : P_84.left R ∧ P_67.right R → P_104.left R ∧ P_104.right R := by
  rintro ⟨hduo, hb⟩
  have hd : P_104.right R := (T_100282 ⟨hb, T_111 hduo⟩).1
  exact ⟨T_100244 ⟨hduo, hd⟩, hd⟩

end DartLean
