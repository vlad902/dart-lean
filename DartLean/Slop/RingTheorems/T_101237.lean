module

public import DartLean.Slop.Distributive.DistributiveACCPGoldie

@[expose] public section

universe u

namespace DartLean

/-! # `T_101237` — right distributive ∧ left ACCP ∧ right Goldie ⟹ right quasi-continuous

**Proof** (engine `DistribACCPGoldie.P_36_P_109_left`, written left-handed for `Rᵐᵒᵖ`).
The ring is a finite product of local rings with nil maximal ideal and right distributive
domains (see `T_101236` for the argument: Tuganbaev 1998, 9.1, 9.2 and 9.20(1), plus a new
left-ACCP step showing each non-domain factor is local).  Each factor is right uniform: a local
right distributive ring is a right chain ring (Stephenson), and in a right distributive domain
`xR ∩ yR = 0` gives `t` with `x t = 0`, `y (1 - t) = 0` (Tuganbaev 5.13(1)), forcing `x = 0` or
`y = 0`.  A right uniform ring is right quasi-continuous (`T_461`), and quasi-continuity passes
to finite products (`MP_5_P_109`).

The rule is uncited; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- **T_101237** (DaRT sides `3:104 ∧ 2:88 ∧ 3:86 ⟹ 3:109`): *a ring whose right ideals form a
distributive lattice, with ACC on principal left ideals, which is right Goldie, is right
quasi-continuous.* -/
@[dart_ring_theorem]
theorem T_101237 : P_104.right R ∧ P_88.left R ∧ P_86.right R → P_109.right R :=
  fun ⟨hd, h88, h86⟩ =>
    (DistribACCPGoldie.P_36_P_109_left (B := Rᵐᵒᵖ) hd (RingProperty.right_op_of_left R h88)
      h86).2

/-- The mirror of **T_101237**: *left distributive ∧ right ACCP ∧ left Goldie ⟹ left
quasi-continuous.* -/
theorem T_101237_left : P_104.left R ∧ P_88.right R ∧ P_86.left R → P_109.left R :=
  fun ⟨hd, h88, h86⟩ => (DistribACCPGoldie.P_36_P_109_left hd h88 h86).2

end DartLean
