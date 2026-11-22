module

public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100565` — right distributive ∧ finite left uniform dimension ⟹ finite right uniform
dimension

**Source.**  A. A. Tuganbaev, *Semidistributive Modules and Rings*, Kluwer (1998), 4.37(2): a
distributive module is finite-dimensional iff it contains no infinite direct sum of nonzero fully
invariant closed submodules.  For `A_A` with `A` right distributive the closed right ideals are
ideals (4.7(2)), and an infinite direct sum of nonzero ideals is also one of left ideals; so
finite left uniform dimension gives finite right uniform dimension (Tuganbaev uses exactly this in
the proof of 9.22).

**Proof formalized** (elementwise and
left-handed; `DistributiveUniformDim.P_85_left_of_P_85_right`).  Let `R` be left distributive
and let `R x₀, R x₁, …` be independent nonzero left ideals.  Stephenson's criterion turns
`R x ∩ R y = 0` into `v` with `v x = 0`, `v y = y`; processing indices one at a time gives, for
each `j` and finite `S`, a separating element `u` with `u xⱼ = xⱼ` and `u xᵢ = 0` (`i ∈ S`,
`i ≠ j`).  Multiplying a relation `xⱼ r = ∑ xᵢ rᵢ` by `u` gives `xⱼ r = 0`, so the right ideals
`xᵢ R` are independent: right uniform dimension is infinite.
-/

variable {R : Type u} [Ring R]

/-- **T_100565, left-handed version** (side codes `2:104 ∧ 3:85 ⟹ 2:85`). -/
theorem T_100565_left : P_104.left R ∧ P_85.right R → P_85.left R := fun ⟨hd, h85⟩ =>
  DistributiveUniformDim.P_85_left_of_P_85_right hd h85

/-- **T_100565** (matching `T_100565/LOG.yaml`, side codes `3:104 ∧ 2:85 ⟹ 3:85`):
*right distributive ∧ finite left uniform dimension ⟹ finite right uniform dimension.* -/
@[dart_ring_theorem]
theorem T_100565 : P_104.right R ∧ P_85.left R → P_85.right R := fun ⟨hd, h85⟩ =>
  T_100565_left (R := Rᵐᵒᵖ) ⟨hd, (RingProperty.left_iff_right_op R).mp h85⟩

end DartLean
