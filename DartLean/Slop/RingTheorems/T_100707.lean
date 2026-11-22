module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100707` — left Noetherian ∧ semicommutative ⟹ ACC on right annihilators

**Proof.**  This project's own.  In a
semicommutative ring (`a b = 0 ⟹ a x b = 0`) every right annihilator
`r(X) = {b | ∀ x ∈ X, x b = 0}` is also a *left* ideal: `x b = 0 ⟹ x c b = 0`.  So an ascending
chain of right annihilators is an ascending chain of left ideals, which stabilises when `R` is
left Noetherian.  (This is shorter than the `l(Y) = l(RYR)` / DCC route of the other route.)

Only ACC on two-sided ideals is used (right annihilators are two-sided here); left annihilators
are always left ideals, so a left Noetherian ring also has ACC on left annihilators, and the
ring has ACC on annihilators on both sides.
-/

variable {R : Type u} [Ring R]

/-- **T_100707** (matching `T_100707/LOG.yaml`, side codes `2:64 ∧ 0:32 ⟹ 3:89`):
*left Noetherian ∧ semicommutative ⟹ ACC on right annihilators.* -/
@[dart_ring_theorem]
theorem T_100707 : P_64.left R ∧ P_32 R → P_89.right R := by
  rintro ⟨h64, h32⟩ f hann hmono
  choose X hX using hann
  have hmem : ∀ n (a : Rᵐᵒᵖ), a ∈ f n ↔ ∀ x ∈ X n, x.unop * a.unop = 0 := by
    intro n a
    rw [hX n]
    refine forall₂_congr fun x _ => ?_
    rw [← MulOpposite.unop_mul, MulOpposite.unop_eq_zero_iff]
  let J : ℕ → Ideal R := fun n =>
    { carrier := {b | ∀ x ∈ X n, x.unop * b = 0}
      zero_mem' := fun x _ => mul_zero _
      add_mem' := fun ha hb x hx => by rw [mul_add, ha x hx, hb x hx, add_zero]
      smul_mem' := fun c b hb x hx => by
        rw [smul_eq_mul, ← mul_assoc]; exact h32 _ _ (hb x hx) c }
  have hJ : ∀ n (b : R), b ∈ J n ↔ MulOpposite.op b ∈ f n := fun n b => by
    rw [hmem]; rfl
  have hJmono : Monotone J := monotone_nat_of_le_succ fun n b hb =>
    (hJ _ b).mpr (hmono n ((hJ n b).mp hb))
  have : IsNoetherian R R := h64
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr this ⟨J, hJmono⟩
  refine ⟨n, fun a ha => ?_⟩
  have h1 : a.unop ∈ J (n + 1) := (hJ _ _).mpr ha
  rw [← show J n = J (n + 1) from hn (n + 1) (Nat.le_succ n)] at h1
  exact (hJ n _).mp h1

/-- **T_100707, mirror** (`3:64 ∧ 0:32 ⟹ 2:89`). -/
theorem T_100707_mirror : P_64.right R ∧ P_32 R → P_89.left R := fun ⟨h64, h32⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_100707 ⟨(RingProperty.right_iff_left_op R).mp h64, P_32.symmetric h32⟩)

end DartLean
