module

public import DartLean.Slop.RingTheorems.T_382
public import DartLean.Slop.RingTheorems.T_383
public import DartLean.Slop.RingTheorems.T_100011
public import DartLean.Slop.RingTheorems.T_100160
public import DartLean.Slop.RingTheorems.T_100524
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100798` — right PCI ∧ left max ∧ countable ⟹ left hereditary

**Proof.**  A case split that the rule engine cannot make; each case is an existing rule.
* `R` semisimple: then `R` is left PCI (`T_383`), hence left hereditary (`T_382`).
* Otherwise the right PCI ring `R` is a (simple) domain (Faith–Damiano, `T_100011` on `Rᵐᵒᵖ`).
  A countable left max domain is left Ore (`T_100524_left`: a non-left-Ore domain has a free left
  ideal of countable rank, and Cantor's argument on a simple quotient of `E(R)` contradicts left
  max).  Left Ore ∧ right PCI ⟹ left PCI (`T_100160`, Cozzens–Faith 6.25), and left PCI ⟹ left
  hereditary (`T_382`, Small / Damiano).

No literature source states the combined rule (this project's own composition; searched DaRT's
publications and the held PCI literature).  Whether `countable` or `left max` can be dropped is
open: right PCI ⟹ left hereditary is an open question.
-/

variable {R : Type u} [Ring R]

/-- **T_100798** (side codes `3:147 ∧ 2:148 ∧ 0:149 ⟹ 2:70`): *right PCI ∧ left max ∧ countable ⟹
left hereditary.* -/
@[dart_ring_theorem]
theorem T_100798 : P_147.right R ∧ P_148.left R ∧ P_149 R → P_70.left R := by
  rintro ⟨hpci, hmax, hc⟩
  by_cases h5 : P_5 R
  · exact (T_382 (T_383 h5).1).2.2
  · have h5' : ¬ P_5 Rᵐᵒᵖ := fun h => h5 ((P_5.symmetric_iff' R).mpr h)
    obtain ⟨-, h8, -⟩ := T_100011 (R := Rᵐᵒᵖ) ⟨hpci, h5'⟩
    have h8' : P_8 R := (P_8.symmetric_iff' R).mpr h8
    have h94 : P_94.left R := T_100524_left ⟨hc, h8', hmax⟩
    exact (T_382 (T_100160 ⟨h94, hpci⟩)).2.2

/-- Mirror of **T_100798** (side codes `2:147 ∧ 3:148 ∧ 0:149 ⟹ 3:70`): *left PCI ∧ right max ∧
countable ⟹ right hereditary.* -/
theorem T_100798_mirror : P_147.left R ∧ P_148.right R ∧ P_149 R → P_70.right R := by
  rintro ⟨hpci, hmax, hc⟩
  exact T_100798 (R := Rᵐᵒᵖ) ⟨(RingProperty.right_op_of_left R hpci), hmax,
    (P_149.symmetric_iff' R).mp hc⟩

end DartLean
