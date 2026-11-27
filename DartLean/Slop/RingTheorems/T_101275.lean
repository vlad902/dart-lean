module

public import DartLean.Slop.Injectivity.AbelianCSMinimalFactor
public import DartLean.Slop.RingTheorems.T_157
public import DartLean.Slop.RingTheorems.T_158
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingTheorems.T_100348
public import DartLean.Slop.RingTheorems.T_100139
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingTheorems.T_100363

@[expose] public section

universe u

namespace DartLean

/-! # `T_101275` — FI-injective (L) ∧ Ikeda–Nakayama (L) ∧ semicommutative ∧ semi-Noetherian (L) ⟹ simple-injective (R)

*"ring is FI-injective on the left AND ring is Ikeda-Nakayama on the left AND ring is
semicommutative AND ring is semi-Noetherian on the left ===> ring is simple-injective on the
right"*.  Continuous (L), which `T_101274`'s argument uses, is implied by FI-injective (L) ∧
Ikeda–Nakayama (L) (`T_100348`, via `T_160`, `T_158`, `T_157`).

**Proof.**  No published source is known; the proof is this project's own.  It is the argument of `T_101274`.  A minimal right ideal lies in the
corner `A = hRh` at a primitive central idempotent `h` (`AbelianCSMinimalFactor`).  `A` is local
and inherits every hypothesis.  Left semi-Noetherian passes to corners (`MP_7_P_176`), and in the
local ring `A` it gives ACC on principal left ideals (`T_100363`).  Then the local case of
`T_101274` applies.  Unlike ACCP (L), semi-Noetherian (L) does not make `R` semiperfect: an
infinite product of fields is an example.  So the reduction here really needs the primitive
central idempotent, not a finite decomposition into local rings.

**Left self-injective form.**  Left self-injective implies FI-injective (L) and Ikeda–Nakayama (L), so the rule with left self-injective in their place is `T_101275_of_P_80`.
-/

variable {R : Type u} [Ring R]

/-- **T_101275** (`2:108 ∧ 2:106 ∧ 0:32 ∧ 2:176 ⟹ 3:107`). -/
@[dart_ring_theorem]
theorem T_101275 :
    P_108.left R ∧ P_106.left R ∧ P_32 R ∧ P_176.left R → P_107.right R :=
  fun ⟨h108, h106, h32, h176⟩ =>
    AbelianCSMinimalFactor.P_107_right_of_corner_P_88
      (T_100348_left ⟨T_160 h108, T_157 (T_158 h106)⟩) h108 h106 h32
      fun he _ h23 => T_100363_left ⟨h23, MP_7_P_176 he h176⟩

/-- The mirror of `T_101275` (`3:108 ∧ 3:106 ∧ 0:32 ∧ 3:176 ⟹ 2:107`), on `Rᵐᵒᵖ`. -/
theorem T_101275_mirror :
    P_108.right R ∧ P_106.right R ∧ P_32 R ∧ P_176.right R → P_107.left R :=
  fun ⟨h108, h106, h32, h176⟩ =>
    P_107.well_defined (RingEquiv.opOp R).symm
      (T_101275 (R := Rᵐᵒᵖ) ⟨h108, h106, P_32.symmetric h32, h176⟩)

/-- Left self-injective ∧ semicommutative ∧ semi-Noetherian (L) ⟹ right
simple-injective. -/
theorem T_101275_of_P_80 : P_80.left R ∧ P_32 R ∧ P_176.left R → P_107.right R :=
  fun ⟨h80, h32, h176⟩ => T_101275 ⟨T_91 h80, T_100139_left h80, h32, h176⟩

end DartLean
