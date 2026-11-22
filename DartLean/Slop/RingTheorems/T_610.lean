module

public import DartLean.Slop.FPF.FPFNonsingularQuotient
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000610`: *"ring is finitely pseudo-Frobenius on the right AND ring is nonsingular
on the right `===>` ring is nonsingular on the left."*

**Citation.** `CITE_000719` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Theorem 3.6
(due to S. Page).

**Proof** (left-handed core `FPFQ.isLeftNonsingular_op`, in
`DartLean/Slop/FPF/FPFNonsingularQuotient.lean`): with `Q` the maximal quotient ring (regular by
Johnson–Utumi), a nonzero `x` killing an essential one-sided ideal `H` gives an idempotent
`0 ≠ e ∈ Qx` with `eH = 0`; FPF yields `0 ≠ y ∈ B` with `y = e y` (a faithful module
`Be × B/K` argument replacing Page's trace-ideal step), and then `y r ∈ H` nonzero gives
`y r = e y r = 0`, a contradiction.

**Sides.** DaRT's literal side codes: hypotheses on side `3`, conclusion on side `2`; the mirror
is `T_610_left`. -/
@[dart_ring_theorem]
theorem T_610 : P_79.{u}.right R ∧ P_73.right R → P_73.left R := fun ⟨h79, h73⟩ =>
  (RingProperty.left_iff_right_op R).2 (FPFQ.isLeftNonsingular_op (B := Rᵐᵒᵖ) h73 h79)

/-- The mirror of `T_610`: left FPF ∧ left nonsingular ⟹ right nonsingular. -/
theorem T_610_left : P_79.{u}.left R ∧ P_73.left R → P_73.right R :=
  fun h => FPFQ.isLeftNonsingular_op h.2 h.1

end DartLean
