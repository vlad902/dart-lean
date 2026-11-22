module

public import DartLean.Slop.RingTheorems.T_101181

@[expose] public section

universe u

namespace DartLean

/-! # `T_101182` — semiprime ∧ left FPF ∧ right quasi-duo ⟹ reduced

**Proof.**  Same as `T_101181` (see its module docstring): quasi-duo enters only through the
annihilator condition, which for a *right* quasi-duo ring is run modulo the maximal right ideals,
i.e. with `K = J(Rᵐᵒᵖ)` read in `R` (`SPFPFQD.jacOpK`, `SPFPFQD.lemmaG_right`): if `𝔫` is a maximal
right ideal (two-sided), `y ∉ 𝔫` and `z y ∈ 𝔫`, then `z ∈ 𝔫`.  The FPF side is unchanged (left FPF,
left generators).  We searched DaRT's publications and the held FPF literature and found no
statement of this rule (`citation: []`).
-/

variable {R : Type u} [Ring R]

/-- **T_101182** (matching `T_101182/LOG.yaml`, `0:11 ∧ 2:79 ∧ 3:96 ⟹ 0:10`): *a semiprime left FPF
right quasi-duo ring is reduced*. -/
@[dart_ring_theorem]
theorem T_101182 : P_11 R ∧ P_79.left R ∧ P_96.right R → P_10 R :=
  fun ⟨hsp, h79, h96⟩ => SPFPFQD.isReduced_of_P_96_right hsp h79 h96

/-- Mirror of `T_101182` (`0:11 ∧ 3:79 ∧ 2:96 ⟹ 0:10`, applied by the engine from
`symmetric: false`; DaRT-shaped row T_101184). -/
theorem T_101182_right : P_11 R ∧ P_79.right R ∧ P_96.left R → P_10 R := by
  rintro ⟨hsp, h79, h96⟩
  have := T_101182 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_11).mp hsp, h79,
    RingProperty.right_op_of_left R h96⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_10).mpr this

end DartLean
