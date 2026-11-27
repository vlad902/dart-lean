module

public import DartLean.Slop.Injectivity.AbelianCSMinimalFactor
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_100139
public import DartLean.Slop.RingProperties.P_88.Meta
public import DartLean.Slop.RingTheorems.T_100746
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.RingTheorems.T_157
public import DartLean.Slop.RingTheorems.T_158

@[expose] public section

universe u

namespace DartLean

/-! # `T_101274` — FI-injective (L) ∧ Ikeda–Nakayama (L) ∧ semicommutative ∧ ACCP (L) ⟹ simple-injective (R)

**Proof.**  No published source is known; the proof is this project's own.  Let `f : T → R` be a map of right `R`-modules from a right ideal with
simple image `V = sR`.

0. *Left continuity.*  Left ACCP makes `R` orthogonally finite (`T_117`) and left Ikeda–Nakayama
   makes it left CS (`T_158`, `T_157`), so it has finite left uniform dimension
   (`CSOrthFinite.P_85_left_of_P_110_left`), and FI-injective (L) ∧ finite uniform dimension (L)
   ⟹ continuous (L) (`T_100746_left`).

1. *Reduction to a local factor* (`AbelianCSMinimalFactor.P_107_right_of_corners`).  `R` is abelian
   (semicommutative) and left CS (continuous).  Every idempotent `e` has `se ∈ {0, s}`.  The left
   ideal `W` of the `y` with `y g = y` for some idempotent `g` with `s g = 0` meets `R s` in `0`;
   by CS it is essential in a summand `R f`, so `s f = 0`, and `h = 1 - f` is a primitive central
   idempotent with `s h = s`.  So `V ⊆ hR`, and `f` extends as soon as `f` restricted to `T h`
   extends over the corner `A = hRh`, which is a ring direct factor of `R`.
2. *The factor.*  `A` inherits left continuity, left FI-injectivity, left Ikeda–Nakayama
   (`MP_100001`), semicommutativity and left ACCP (`MP_7`).  It has only trivial idempotents, so it
   is local (`T_137`, `T_133`, `T_476`).
3. *The local case* (`AbelianCSMinimalFactor.P_107_right_of_local`).  If `soc(A_A) = 0`, `A` is
   vacuously right simple-injective (`T_575`).  Otherwise `A` is right Kasch (`T_252`), right duo
   (`T_160`, `T_100706`), right CS (`T_100586`), left Kasch (`T_100991`), left and then right
   T-nilpotent (`T_101028`, `T_100973`), right perfect (`T_105`), hence quasi-Frobenius
   (`T_101080`) and right self-injective.

**Left self-injective form.**  Left self-injective implies FI-injective (L) and Ikeda–Nakayama (L)
(`T_91`, `T_100139`), so the rule with left self-injective in their
place is `T_101274_of_P_80`.  Semicommutative cannot
be weakened to abelian: the opposite of `R_101434` (Iovanov's profinite algebra) is a
counterexample, among other table rings.
-/

variable {R : Type u} [Ring R]

/-- **T_101274** (`2:108 ∧ 2:106 ∧ 0:32 ∧ 2:88 ⟹ 3:107`): "ring is FI-injective on the left AND
ring is Ikeda-Nakayama on the left AND ring is semicommutative AND ring is ACC principal on the
left ===> ring is simple-injective on the right". -/
@[dart_ring_theorem]
theorem T_101274 :
    P_108.left R ∧ P_106.left R ∧ P_32 R ∧ P_88.left R → P_107.right R :=
  fun ⟨h108, h106, h32, h88⟩ =>
    have h92 : P_92.left R := T_100746_left ⟨h108,
      CSOrthFinite.P_85_left_of_P_110_left (T_117_of_left h88) (T_157 (T_158 h106))⟩
    AbelianCSMinimalFactor.P_107_right_of_corner_P_88 h92 h108 h106 h32
      fun he _ _ => MP_7_P_88 he h88

/-- The mirror of `T_101274` (`3:108 ∧ 3:106 ∧ 0:32 ∧ 3:88 ⟹ 2:107`), on `Rᵐᵒᵖ`. -/
theorem T_101274_mirror :
    P_108.right R ∧ P_106.right R ∧ P_32 R ∧ P_88.right R → P_107.left R :=
  fun ⟨h108, h106, h32, h88⟩ =>
    P_107.well_defined (RingEquiv.opOp R).symm
      (T_101274 (R := Rᵐᵒᵖ) ⟨h108, h106, P_32.symmetric h32, h88⟩)

/-- Left self-injective ∧ semicommutative ∧ ACCP (L) ⟹ right
simple-injective. -/
theorem T_101274_of_P_80 : P_80.left R ∧ P_32 R ∧ P_88.left R → P_107.right R :=
  fun ⟨h80, h32, h88⟩ => T_101274 ⟨T_91 h80, T_100139_left h80, h32, h88⟩

end DartLean
