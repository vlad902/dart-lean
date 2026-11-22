module

public import DartLean.Slop.Duo.LamDugasQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100241` — right primitive right quasi-duo ⟹ division ring

**Citation** (`T_100241/CITE.yaml`): T. Y. Lam and A. S. Dugas, *Quasi-duo rings and stable range
descent*, J. Pure Appl. Algebra 195 (2005), Proposition 4.1.

Proof (left-handed, `LDQD.P_2_of_P_74_left_of_P_96_left`): for `0 ≠ m` in a faithful simple module,
`ann(m)` is a maximal left ideal, two-sided by quasi-duo, so it kills the whole module and is `0`
by faithfulness; a ring with `⊥` maximal is a division ring.  No strengthening; mirror proved. -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_100241** (left). -/
theorem T_100241_mirror (h : P_74.left R ∧ P_96.left R) : P_2 R :=
  LDQD.P_2_of_P_74_left_of_P_96_left h.1 h.2

/-- **T_100241**: right primitive ∧ right quasi-duo ⟹ division ring. -/
@[dart_ring_theorem]
theorem T_100241 (h : P_74.right R ∧ P_96.right R) : P_2 R :=
  (SymmetricRingProperty.symmetric_iff R P_2).mpr (T_100241_mirror (R := Rᵐᵒᵖ) h)

end DartLean
