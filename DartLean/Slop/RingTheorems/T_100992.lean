module

public import DartLean.Slop.QuasiFrobenius.KaschACCPHelpers
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.Socle.VRingRightNonsingularHelpers

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100992` — right Kasch ∧ simple right socle ∧ left ACCP ⟹ local ∧ left Kasch

**Citation.**  None: this project's own proof.  Without left ACCP it fails: the Faith–Menal ring
`RING_56` is right Kasch with simple right socle and not semilocal.

**Proof** (`DartLean/Slop/QuasiFrobenius/KaschACCPHelpers.lean`, applied to `Rᵐᵒᵖ`).  A simple right socle means
there is only one minimal right ideal at all, so the hypothesis of
`KaschACCP.isSemiperfectRing_and_P_81_right` holds (`KaschACCP.uniqueAtom_of_P_98`): `R` is
semiperfect and left Kasch, and every summand `eᵢR` of `1 = ∑ eᵢ` contains a minimal right ideal.
These all equal the socle, and orthogonality forces a single summand, `e₁ = 1`, which is a local
idempotent: `R` is local (`KaschACCP.isLocalRing_of_P_98`).

A simple socle is nonzero.
-/

variable {R : Type u} [Ring R]

/-- **T_100992** (side codes `3:81 ∧ 3:98 ∧ 2:88 ⟹ 0:23 ∧ 2:81`): *right Kasch ∧ simple right socle ∧
ACC on principal left ideals ⟹ local ∧ left Kasch.* -/
@[dart_ring_theorem]
theorem T_100992 : P_81.right R ∧ P_98.right R ∧ P_88.left R → P_23 R ∧ P_81.left R :=
  fun ⟨h81, h98, h88⟩ => by
    have hacc := VRingRightNonsingular.acc_op_of_P_88_left h88
    have h39 : P_39 Rᵐᵒᵖ := P_39.symmetric (T_117_of_left h88)
    have hloc : IsLocalRing Rᵐᵒᵖ := KaschACCP.isLocalRing_of_P_98 h81 h98 hacc h39
    obtain ⟨-, hK⟩ := KaschACCP.isSemiperfectRing_and_P_81_right (R := Rᵐᵒᵖ) h81 hacc h39
      (KaschACCP.uniqueAtom_of_P_98 h98)
    exact ⟨P_23.well_defined (RingEquiv.opOp R).symm (P_23.symmetric hloc),
      P_81.well_defined (RingEquiv.opOp R).symm hK⟩

/-- **T_100992, mirror** (side codes `2:81 ∧ 2:98 ∧ 3:88 ⟹ 0:23 ∧ 3:81`). -/
theorem T_100992_right : P_81.left R ∧ P_98.left R ∧ P_88.right R → P_23 R ∧ P_81.right R :=
  fun ⟨h81, h98, h88⟩ => by
    obtain ⟨h23, hK⟩ := T_100992 (R := Rᵐᵒᵖ) ⟨P_81.well_defined (RingEquiv.opOp R) h81,
      P_98.well_defined (RingEquiv.opOp R) h98, h88⟩
    exact ⟨P_23.well_defined (RingEquiv.opOp R).symm (P_23.symmetric h23), hK⟩

end DartLean
