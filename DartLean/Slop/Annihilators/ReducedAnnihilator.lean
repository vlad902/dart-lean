module

public import DartLean.Slop.RingProperties.P_89.Def
public import Mathlib.RingTheory.Nilpotent.Defs

/-! # Annihilators in reduced rings

In a reduced ring `x * y = 0 ↔ y * x = 0`, so left and right annihilators of a set coincide.
Consequently ACC on left annihilators (`P_89.left`) and ACC on right annihilators (`P_89.right`)
are the same condition (`P_89_left_iff_right_of_isReduced`).  Used by T_100218 and T_100299. -/

@[expose] public section

universe u

namespace DartLean

namespace ReducedAnn

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a reduced ring, `x * y = 0 → y * x = 0`: `(y x)² = y (x y) x = 0`. -/
theorem mul_eq_zero_symm [IsReduced R] {x y : R} (h : x * y = 0) : y * x = 0 :=
  IsReduced.eq_zero _ ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc x, h, zero_mul, mul_zero]⟩

theorem mul_eq_zero_comm [IsReduced R] {x y : R} : x * y = 0 ↔ y * x = 0 :=
  ⟨mul_eq_zero_symm, mul_eq_zero_symm⟩

/-- In a reduced ring, ACC on left annihilators transfers to `Rᵐᵒᵖ` (= ACC on right
annihilators). -/
theorem P_89_op_of_isReduced [IsReduced R] (h : P_89.toPred R) : P_89.toPred Rᵐᵒᵖ := by
  intro f hann hmono
  set g : ℕ → Set R := fun n => {b : R | op b ∈ f n} with hg
  have hgann : ∀ n, ∃ X : Set R, g n = {a : R | ∀ x ∈ X, a * x = 0} := by
    intro n
    obtain ⟨X, hX⟩ := hann n
    refine ⟨{y : R | op y ∈ X}, ?_⟩
    ext b
    simp only [hg, hX, Set.mem_ofPred_eq]
    constructor
    · intro hb y hy
      have := congrArg unop (hb (op y) hy)
      simpa [mul_eq_zero_comm (x := y)] using this
    · intro hb x hx
      have := hb (unop x) (by simpa using hx)
      rw [mul_eq_zero_comm] at this
      simpa using congrArg op this
  obtain ⟨n, hn⟩ := h g hgann (fun n b hb => hmono n hb)
  refine ⟨n, fun a ha => ?_⟩
  have : unop a ∈ g n := hn (show op (unop a) ∈ f (n + 1) by simpa using ha)
  simpa [hg] using this

/-- **In a reduced ring, ACC on left annihilators ⟺ ACC on right annihilators.** -/
theorem P_89_left_iff_right_of_isReduced [IsReduced R] : P_89.left R ↔ P_89.right R :=
  ⟨P_89_op_of_isReduced, fun h => (RingProperty.left_iff_right_op R).mpr
    (P_89_op_of_isReduced (R := Rᵐᵒᵖ) h)⟩

end ReducedAnn

end DartLean
