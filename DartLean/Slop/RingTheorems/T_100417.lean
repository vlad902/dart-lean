module

public import DartLean.Slop.Injectivity.InjectivityRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100417` — a right duo right FPF ring is right quasi-continuous

**Citation** (`T_100417/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Ser. 88 (1984), Prop. 3.1A.2 (for two-sided ideals
`I ∩ K = 0` of a right FPF ring, `R = l(I) + l(K)`), combined with W. K. Nicholson and
M. F. Yousif, *Quasi-Frobenius Rings* (2003), Thm 6.31 ((4) ⟹ quasi-continuous).  The
statement is exactly the entry's.

Left-handed core: `InjectivityRules.P_109_left_of_duo_fpf` (via `FPFQuot.exists_one_eq_add` =
FP 3.1A.2 and `p109_of_annSplit` = NY 6.31). -/

variable {R : Type u} [Ring R]

/-- **T_100417**: right duo ∧ right FPF ⟹ right quasi-continuous. -/
@[dart_ring_theorem]
theorem T_100417 :
    P_84.right R ∧ P_79.{u}.right R → P_109.right R :=
  fun ⟨hc0, hc1⟩ => (show P_84.right R → P_79.{u}.right R → P_109.right R from InjectivityRules.P_109_left_of_duo_fpf (R := Rᵐᵒᵖ)) hc0 hc1

end DartLean
