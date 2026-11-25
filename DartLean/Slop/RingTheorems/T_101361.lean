module

public import DartLean.Slop.ChainConditions.BezoutACCPStarElement
public import DartLean.Slop.ChainConditions.BezoutACCPSemiNoetherian
public import DartLean.Slop.RingTheorems.T_100874
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101361` — semiprime ∧ Goldie (L or R) ∧ Bezout (L) ∧ ACC principal (R) ⟹ semi-Noetherian (R)

DaRT sides: `P_67` (Bezout) is on the **left**; `P_88` (ACC on principal ideals) and the
conclusion `P_176` (semi-Noetherian: every nonzero right ideal has a maximal submodule) are on the
**right**; `P_86` (Goldie) is on **either** side (side code `4`).  It is the right-hand twin of
`T_101265` (same hypotheses with Goldie on the left, conclusion on the left).

**Proof.**  This project's own argument.  Suppose some nonzero right ideal has no maximal
submodule, and let `I` be the sum of all such right ideals.

1. `I` has no maximal submodule, is two-sided (`r I` is an image of `I`), and lies in every
   maximal right ideal, so `I ⊆ J(R)`.
2. With `E = ann(I)` (left = right annihilator, by semiprimeness), `I ⊕ E` is an essential
   one-sided ideal on the Goldie side, so it contains a regular `x = c + e`
   (`BezoutStar.exists_regular_add_ann`).  In a semiprime Goldie ring `x` is a (★)-element
   (`BezoutStar.isStarElement_of_mem_nonZeroDivisors`).
3. `T = I + E` is a two-sided ideal containing `x`, so by
   `BezoutStar.isDCCPrincipalRight_quotient`, `R ⧸ T` has DCC on principal left ideals and is right
   perfect, hence a right max ring.
4. If `I ≠ I T` then `I ⧸ I T` is a nonzero right `R ⧸ T`-module, so it has a maximal submodule,
   and so does `I` (`BezoutStar.exists_covBy_of_not_le_smul`): a contradiction.
5. Otherwise `I = I T = I I ⊆ I J` (`I E = 0`).  Left Bezout writes every element of `I J` as one
   product `b c` with `b ∈ I`, `c ∈ J` (`BezoutACCPSemiNoetherian.exists_eq_mul_of_mem_smul`), and
   right ACCP then forces `I = 0` (`SerialRightACCP.eq_zero_of_forall_eq_mul_jacobson`): a
   contradiction.

No passage to the ring `R ⧸ E` (or transfer of the Goldie conditions to it) is needed: the
(★)-element is the regular element `x` of `R` itself, and `BezoutStar.isDCCPrincipalRight_quotient`
is applied to `T = I + E`.

**Generalization.**  The statement has Goldie on the left; the proof works for Goldie on either
side.  Weaker forms (no Goldie hypothesis; prime without Goldie) are open.

**Citation.**  No published source is known.  Inputs: Bass's Theorem P (Lam, *A First
Course in Noncommutative Rings*, 2nd ed., (23.20)) and Goldie's theorem (Lam, *Lectures on Modules
and Rings*, (11.13)–(11.14)).
-/

namespace SemiprimeBezoutACCPSemiNoetherian

open MulOpposite BezoutACCP

variable {R : Type u} [Ring R]

/-- **T_101361 core**, stated over `A = Rᵐᵒᵖ`: every nonzero right ideal of `R` has a maximal
submodule. -/
theorem exists_covBy (h11 : P_11 R) (h86 : P_86.left R ∨ P_86.right R) [IsBezout R]
    (h88 : P_88.right R) (N : Ideal Rᵐᵒᵖ) (hN : N ≠ ⊥) : ∃ C, C ⋖ N := by
  by_contra hcon
  push Not at hcon
  have hNmax : NoMaxSub N := hcon
  /- Step 1: the largest right ideal `I` with no maximal submodule. -/
  set I : Ideal Rᵐᵒᵖ := sSup {K : Ideal Rᵐᵒᵖ | NoMaxSub K} with hIdef
  have hImax : NoMaxSub I := noMaxSub_sSup fun K hK => hK
  have hNI : N ≤ I := le_sSup hNmax
  have hIr : ∀ i ∈ I, ∀ r : Rᵐᵒᵖ, i * r ∈ I := fun i hi r =>
    (le_sSup (show _ ∈ {K : Ideal Rᵐᵒᵖ | NoMaxSub K} from hImax.map (LinearMap.mulRight _ r)))
      ⟨i, hi, rfl⟩
  have hIJ : I ≤ Ring.jacobson Rᵐᵒᵖ :=
    le_sInf fun m hm => hImax.le_of_covBy_top (IsCoatom.covBy_top hm)
  /- Step 2: a regular `c + e` with `c ∈ I` and `e` annihilating `I`. -/
  obtain ⟨c, hcI, e, he, hreg⟩ := BezoutStar.exists_regular_add_ann h11 h86 I hIr
  let E : Ideal Rᵐᵒᵖ :=
    { carrier := {x | ∀ i ∈ I, x * i = 0 ∧ i * x = 0}
      add_mem' := fun {x y} hx hy i hi => by
        rw [add_mul, mul_add, (hx i hi).1, (hy i hi).1, (hx i hi).2, (hy i hi).2]
        exact ⟨add_zero 0, add_zero 0⟩
      zero_mem' := fun i _ => ⟨zero_mul i, mul_zero i⟩
      smul_mem' := fun a x hx i hi => by
        change a * x * i = 0 ∧ i * (a * x) = 0
        rw [mul_assoc, (hx i hi).1, ← mul_assoc, (hx _ (hIr i hi a)).2]
        exact ⟨mul_zero a, rfl⟩ }
  have hEI : ∀ x ∈ E, ∀ i ∈ I, x * i = 0 := fun x hx i hi => (hx i hi).1
  let T : Ideal Rᵐᵒᵖ := I ⊔ E
  have hT : T.IsTwoSided := ⟨fun {x} b hx => by
    obtain ⟨i, hi, x', hx', rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    refine Submodule.add_mem_sup (hIr i hi b) fun j hj => ?_
    change x' * b * j = 0 ∧ j * (x' * b) = 0
    have h1 : x' * (b * j) = 0 := (hx' _ (I.smul_mem b hj)).1
    rw [mul_assoc, h1, ← mul_assoc, (hx' j hj).2, zero_mul]
    exact ⟨rfl, rfl⟩⟩
  have hxT : op (c + e).unop ∈ T := by
    rw [op_unop]; exact Submodule.add_mem_sup hcI he
  have hstar : BezoutStar.IsStarElement (c + e).unop :=
    BezoutStar.isStarElement_of_mem_nonZeroDivisors h11 h86
      (unop_mem_nonZeroDivisors_iff.mpr hreg)
  /- Step 3: `Rᵐᵒᵖ ⧸ T` has DCC on principal right ideals. -/
  have hdcc := BezoutStar.isDCCPrincipalRight_quotient h88 hstar T hxT
  by_cases hle : I ≤ T • I
  · /- Step 5: `I = I T ⊆ I J` forces `I = 0`. -/
    have hTI : T • I ≤ Ring.jacobson Rᵐᵒᵖ • I := by
      refine Submodule.smul_le.mpr fun t ht n hn => ?_
      obtain ⟨i, hi, x', hx', rfl⟩ := Submodule.mem_sup.mp ht
      rw [add_smul, smul_eq_mul x' n, hEI x' hx' n hn, add_zero]
      exact Submodule.smul_mem_smul (hIJ hi) hn
    have hS : ∀ a ∈ {a : R | op a ∈ I}, a ≠ 0 →
        ∃ b ∈ {a : R | op a ∈ I}, ∃ c ∈ Ring.jacobson R, a = b * c := by
      intro a ha _
      obtain ⟨b, hb, c, hc, hbc⟩ :=
        BezoutACCPSemiNoetherian.exists_eq_mul_of_mem_smul I (hTI (hle ha))
      exact ⟨b, hb, c, hc, by simpa using hbc⟩
    apply hN
    rw [Submodule.eq_bot_iff]
    intro x hx
    have := SerialRightACCP.eq_zero_of_forall_eq_mul_jacobson h88 hS
      (a := x.unop) (by simpa using hNI hx)
    simpa using congrArg op this
  · /- Step 4: `I ≠ I T` gives a maximal submodule of `I`. -/
    obtain ⟨C, hC⟩ := BezoutStar.exists_covBy_of_not_le_smul T hdcc I hle
    exact hImax C hC

end SemiprimeBezoutACCPSemiNoetherian

variable {R : Type u} [Ring R]

/-- **T_101361** (DaRT sides): semiprime ∧ Goldie (left or right) ∧ left Bezout ∧ ACC on principal
right ideals ⟹ right semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_101361 : P_11 R ∧ (P_86.left R ∨ P_86.right R) ∧ P_67.left R ∧ P_88.right R →
    P_176.right R := by
  rintro ⟨h11, h86, h67, h88⟩
  have : IsBezout R := h67
  exact BezoutACCP.P_176_left_of_forall_covBy (R := Rᵐᵒᵖ) fun N hN =>
    SemiprimeBezoutACCPSemiNoetherian.exists_covBy h11 h86 h88 N hN

/-- The mirror of `T_101361`: semiprime ∧ Goldie (left or right) ∧ right Bezout ∧ ACC on principal
left ideals ⟹ left semi-Noetherian. -/
theorem T_101361_mirror : P_11 R ∧ (P_86.left R ∨ P_86.right R) ∧ P_67.right R ∧ P_88.left R →
    P_176.left R :=
  fun ⟨h11, h86, h67, h88⟩ => (RingProperty.left_iff_right_op R).mpr (T_101361 (R := Rᵐᵒᵖ)
    ⟨P_11.symmetric h11, h86.symm.imp id (RingProperty.right_op_of_left R), h67,
      RingProperty.right_op_of_left R h88⟩)

end DartLean
