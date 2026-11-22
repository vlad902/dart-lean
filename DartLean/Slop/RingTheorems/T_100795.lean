module

public import DartLean.Slop.Socle.VRingRightNonsingularHelpers
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100795` — right V ∧ left Rickart ⟹ right nonsingular

**Proof** (this project's own; a search of the held V-ring / fully idempotent literature found no
source).  Let `R` be right V and `z ∈ Z_r(R)` (right singular ideal, two-sided).  A right V ring
is fully right idempotent, so `z ∈ zRzR`, i.e. `z = z w` with `w ∈ RzR ⊆ Z_r`.  Put `v = 1 - w`;
then `z ∈ l(v)`, and `l(v) ⊆ Z_r` (`a v = 0` gives `a = a w`).  Left Rickart gives `l(v) = R e`
with `e = e²`; then `e ∈ Z_r` is an idempotent, so `e = 0` (`eR ∩ r(e) = 0` with `r(e)` essential),
hence `l(v) = 0` and `z = 0`.  Only full right idempotence of the V hypothesis is used.

The Lean proof works left-handed in `Rᵐᵒᵖ`
(`VRingRightNonsingular.isLeftNonsingular_of_rickart`). -/

variable {R : Type u} [Ring R]

/-- **T_100795** (DaRT side codes `3:75 ∧ 2:72 ⟹ 3:73`): a right V ring that is left Rickart is right
nonsingular. -/
@[dart_ring_theorem]
theorem T_100795 : P_75.right R ∧ P_72.left R → P_73.right R := fun ⟨hV, hR⟩ =>
  VRingRightNonsingular.isLeftNonsingular_of_rickart hV
    (VRingRightNonsingular.rickart_op_of_P_72_left hR)

/-- **T_100795, mirror** (`2:75 ∧ 3:72 ⟹ 2:73`): a left V ring that is right Rickart is left
nonsingular. -/
theorem T_100795_left : P_75.left R ∧ P_72.right R → P_73.left R := fun ⟨hV, hR⟩ =>
  (RingProperty.left_iff_right_op (P := P_73) R).mpr
    (T_100795 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op (P := P_75) R).mp hV, hR⟩)

end DartLean
