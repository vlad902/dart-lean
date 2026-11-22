module

public import DartLean.Slop.Duo.DuoTransferHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100587` — right duo ∧ left finitely cogenerated ⟹ right finitely cogenerated

**Proof (the duo trick).**  Every right ideal is two-sided, hence a left ideal with the same
underlying set.  A family of right ideals with zero intersection is therefore a family of left
ideals with zero intersection, and left finite cogeneration (`PROP_000103` is stated as "every
family of submodules of `R` with zero intersection has a finite subfamily with zero intersection")
gives a finite subfamily with zero intersection.  With DaRT's intersection definition no detour through the socle (left
socle essential of finite length) is needed.
Lean: `DuoTransfer.P_103_left_of_duo` (the mirror form), via `DistributiveQuasiDuo.opIdeal`.

The side pairing matters: left duo ∧ left finitely cogenerated ⟹ right finitely cogenerated
clashes with DaRT's table (`RING_110`).  No published source is known; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- Mirror of T_100587 (`2:84 ∧ 3:103 ⟹ 2:103`). -/
theorem T_100587_left : P_84.left R ∧ P_103.right R → P_103.left R :=
  fun ⟨hduo, h⟩ => DuoTransfer.P_103_left_of_duo hduo h

/-- **T_100587** (`3:84 ∧ 2:103 ⟹ 3:103`): *right duo ∧ left finitely cogenerated ⟹ right finitely
cogenerated.* -/
@[dart_ring_theorem]
theorem T_100587 : P_84.right R ∧ P_103.left R → P_103.right R :=
  fun ⟨hduo, h⟩ =>
    DuoTransfer.P_103_left_of_duo (R := Rᵐᵒᵖ) hduo ((RingProperty.left_iff_right_op R).mp h)

end DartLean
