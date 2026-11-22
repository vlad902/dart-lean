module

public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo
public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_100832` — for a left Kasch ring, right McCoy ⟺ left quasi-duo

The new direction is `2:81 ∧ 3:156 ⟹ 2:96`; the converse (left quasi-duo ∧ left Kasch ⟹ right McCoy)
is `LocalQuasiDuoMcCoy.P_156_right_of_P_96_of_P_81`.

**Proof.**  Elementary; no literature source is known.  Lemma T: in a right McCoy ring a
maximal left ideal `N` with `N y = 0` for some `y ≠ 0` is two-sided.  If `n ∈ N`, `n a ∉ N`, then
`1 = m + w n a` with `m ∈ N`, so `y = w n a y`.  Put `c = w n`, `d = a c - 1`: then `c y = 0`,
`c a y = y`, `d y = -y`, `d a y = 0`, so `(c + d X)(y + a y X) = 0` with both factors nonzero,
while `c r = d r = 0` forces `r = a c r - d r = 0` — not right McCoy.  Left Kasch gives every
maximal left ideal such a `y`.  The Lean proof is
`McCoyKaschQD.P_96_left_of_P_81_left_of_P_156_right`.
-/

variable {R : Type u} [Ring R]

/-- **T_100832** (matching `T_100832/LOG.yaml`, side codes `2:81 ∧ 3:156 ⟺ 2:81 ∧ 2:96`): *for a
left Kasch ring, right McCoy ⟺ left quasi-duo.* -/
@[dart_ring_theorem]
theorem T_100832 : P_81.left R ∧ P_156.right R ↔ P_81.left R ∧ P_96.left R :=
  ⟨fun ⟨h81, h156⟩ => ⟨h81, McCoyKaschQD.P_96_left_of_P_81_left_of_P_156_right h81 h156⟩,
    fun ⟨h81, h96⟩ => ⟨h81, LocalQuasiDuoMcCoy.P_156_right_of_P_96_of_P_81 h96 h81⟩⟩

/-- **T_100832, mirror** (`3:81 ∧ 2:156 ⟺ 3:81 ∧ 3:96`), applied to `Rᵐᵒᵖ`. -/
theorem T_100832_right : P_81.right R ∧ P_156.left R ↔ P_81.right R ∧ P_96.right R := by
  rw [RingProperty.left_iff_right_op (P := P_156) R]
  exact T_100832 (R := Rᵐᵒᵖ)

end DartLean
