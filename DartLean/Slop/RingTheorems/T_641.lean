module

public import DartLean.Slop.Duo.LamDugasQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_641` — right primitive right quasi-duo ⟹ division ring

**Citation** (DaRT `CITE_000747`, for `LOG_000641`): C. Huh, S. H. Jang, C. O. Kim and Y. Lee,
*Rings whose maximal one-sided ideals are two-sided*, Bull. Korean Math. Soc. **39** (2002)
411–422, Corollary 2, p. 413.  Also T. Y. Lam and A. S. Dugas, *Quasi-duo rings and stable range
descent*, J. Pure Appl. Algebra 195 (2005), Proposition 4.1.

**Sidedness.**  Both hypotheses are on the right (`3:74 ∧ 3:96 ⟹ 0:2`); the row is not
symmetric, so the engine also applies the left mirror `T_641_mirror`.

Proof (left-handed, `LDQD.P_2_of_P_74_left_of_P_96_left`): for `0 ≠ m` in a faithful simple module,
`ann(m)` is a maximal left ideal, two-sided by quasi-duo, so it kills the whole module and is `0`
by faithfulness; a ring with `⊥` maximal is a division ring.  No strengthening. -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_641** (left). -/
theorem T_641_mirror (h : P_74.left R ∧ P_96.left R) : P_2 R :=
  LDQD.P_2_of_P_74_left_of_P_96_left h.1 h.2

/-- **T_641**: right primitive ∧ right quasi-duo ⟹ division ring. -/
@[dart_ring_theorem]
theorem T_641 (h : P_74.right R ∧ P_96.right R) : P_2 R :=
  (SymmetricRingProperty.symmetric_iff R P_2).mpr (T_641_mirror (R := Rᵐᵒᵖ) h)

end DartLean
