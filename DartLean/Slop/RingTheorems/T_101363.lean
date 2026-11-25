module

public import DartLean.Slop.ChainConditions.BezoutACCPStarElement
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101363` — prime ∧ Goldie (L or R) ∧ Bezout (L) ∧ ACC principal (R) ∧ ¬semiprimitive ⟹ semilocal

DaRT sides: `P_67` (Bezout) is on the **left**, `P_88` (ACC on principal ideals) on the **right**,
`P_86` (Goldie) on **either** side (side code `4`).

**Proof.**  This project's own argument.  Let `R` be prime, Goldie on one side, left Bezout, with
ACC on principal right ideals and `J = J(R) ≠ 0`.

1. `J` is a nonzero two-sided ideal of a prime ring, hence an essential one-sided ideal on the
   Goldie side (`Goldie.isEssential_of_prime`), so it contains a regular element `a`
   (`Goldie.exists_mem_nonZeroDivisors_of_isEssential`; on `Rᵐᵒᵖ` for right Goldie).
2. In a semiprime Goldie ring a regular element is a (★)-element: every factorization `a = c d`
   has `l(d) = 0` and `r(c) = 0` (`BezoutStar.isStarElement_of_mem_nonZeroDivisors`, via the Ore
   condition).
3. `BezoutStar.P_24_of_mem_jacobson`: `Rd ↦ cR` (for `a = c d`) is an order-reversing
   injection of the principal left ideals above `Ra` into the principal right ideals, so right ACCP
   gives DCC on principal left ideals of `R ⧸ J` (left Bezout turns `R y + R a` principal).  Bass's
   Theorem P then makes the semiprimitive ring `R ⧸ J` semisimple.

**Generalization.**  The statement has Goldie on the left; the proof works for Goldie on either
side.  This contains the left PIR form `prime ∧ PIR (L) ∧ ACCP (R) ∧ ¬semiprimitive ⟹ semilocal`
(a left PIR is left Noetherian, hence left Goldie) and the domain form.  The semiprime form is false
(products such as `K[x; σ] × ℤ_(p)`).

**Citation.**  No published source is known.  Inputs: Bass's Theorem P (Lam, *A First Course in
Noncommutative Rings*,
2nd ed., (23.20)) and Goldie's theorem (Lam, *Lectures on Modules and Rings*, (11.13)–(11.14)).
-/

namespace PrimeBezoutACCPSemilocal

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a prime ring that is Goldie on either side, `J(R) ≠ 0` contains a regular element. -/
theorem exists_regular_mem_jacobson (h9 : P_9 R) (h86 : P_86.left R ∨ P_86.right R)
    (hJ : Ring.jacobson R ≠ ⊥) : ∃ a ∈ Ring.jacobson R, a ∈ nonZeroDivisors R := by
  rcases h86 with ⟨hdim, hacc⟩ | ⟨hdim, hacc⟩
  · have hsemi := Goldie.semiprime_of_prime h9
    exact Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi
      (Goldie.isLeftNonsingular_of_semiprime hsemi hacc) hdim
      (Goldie.isEssential_of_prime h9 (fun a ha r => Ideal.mul_mem_right r _ ha) hJ)
  · have h9' : P_9 Rᵐᵒᵖ := P_9.symmetric h9
    have hsemi := Goldie.semiprime_of_prime h9'
    have hJ' : Ring.jacobson Rᵐᵒᵖ ≠ ⊥ := by
      obtain ⟨a, haJ, ha0⟩ := (Submodule.ne_bot_iff _).mp hJ
      exact (Submodule.ne_bot_iff _).mpr ⟨op a,
        TauCeti.Ring.mem_jacobson_mulOpposite_iff.mpr haJ, fun h => ha0 (op_injective h)⟩
    obtain ⟨a, haJ, hreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi
      (Goldie.isLeftNonsingular_of_semiprime hsemi hacc) hdim
      (Goldie.isEssential_of_prime h9' (fun a ha r => Ideal.mul_mem_right r _ ha) hJ')
    exact ⟨a.unop, TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp haJ,
      unop_mem_nonZeroDivisors_iff.mpr hreg⟩

end PrimeBezoutACCPSemilocal

variable {R : Type u} [Ring R]

/-- **T_101363** (DaRT sides): prime ∧ Goldie (left or right) ∧ left Bezout ∧ ACC on principal
right ideals ∧ not semiprimitive ⟹ semilocal. -/
@[dart_ring_theorem]
theorem T_101363 : P_9 R ∧ (P_86.left R ∨ P_86.right R) ∧ P_67.left R ∧ P_88.right R ∧
    ¬ P_6 R → P_24 R := by
  rintro ⟨h9, h86, h67, h88, h6⟩
  have : IsBezout R := h67
  obtain ⟨a, haJ, hreg⟩ := PrimeBezoutACCPSemilocal.exists_regular_mem_jacobson h9 h86 h6
  exact BezoutStar.P_24_of_mem_jacobson h88
    (BezoutStar.isStarElement_of_mem_nonZeroDivisors (Goldie.semiprime_of_prime h9) h86 hreg) haJ

/-- The mirror of `T_101363`: prime ∧ Goldie (left or right) ∧ right Bezout ∧ ACC on principal
left ideals ∧ not semiprimitive ⟹ semilocal. -/
theorem T_101363_mirror : P_9 R ∧ (P_86.left R ∨ P_86.right R) ∧ P_67.right R ∧ P_88.left R ∧
    ¬ P_6 R → P_24 R := by
  rintro ⟨h9, h86, h67, h88, h6⟩
  refine (SymmetricRingProperty.symmetric_iff' R P_24).mpr (T_101363 (R := Rᵐᵒᵖ)
    ⟨P_9.symmetric h9, h86.symm.imp id (RingProperty.right_op_of_left R), h67,
      RingProperty.right_op_of_left R h88, fun h => h6 ?_⟩)
  exact (SymmetricRingProperty.symmetric_iff' R P_6).mpr h

end DartLean
