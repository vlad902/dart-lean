module

public import DartLean.Slop.RingTheorems.T_100248

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000612`: *"ring is finitely pseudo-Frobenius on the right AND ring is nonsingular on
the left and right AND ring is semihereditary on the right `<==>` ring is finitely
pseudo-Frobenius on the right AND ring is nonsingular on the left and right AND ring is
semihereditary on the left AND ring is coherent on the right."*

**Citation.** `CITE_000721` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Theorem 3.31.1, p. 3.32.

**Proof.** `T_100248`, which needs only right nonsingularity: left semihereditary ∧ right
coherent ⟹ right semihereditary holds in every ring (`P_71_right_of_P_71_left_of_P_87_right`);
conversely right semihereditary gives right coherent (`T_60`) and, with right FPF and right
nonsingular, left semihereditary.

**Sides.** DaRT's literal codes (`79` and `71` on side `3`, `73` on side `1`, `71` on side `2`,
`87` on side `3`). -/
@[dart_ring_theorem]
theorem T_612 : P_79.{u}.right R ∧ (P_73.left R ∧ P_73.right R) ∧ P_71.right R ↔
    P_79.{u}.right R ∧ (P_73.left R ∧ P_73.right R) ∧ P_71.left R ∧ P_87.right R := by
  refine and_congr_right_iff.mpr fun hfpf => and_congr_right_iff.mpr fun hns => ?_
  constructor
  · intro h71
    exact (T_100248.mpr ⟨hfpf, hns.2, h71⟩).2.2
  · intro h
    exact (T_100248.mp ⟨hfpf, hns.2, h⟩).2.2

end DartLean
