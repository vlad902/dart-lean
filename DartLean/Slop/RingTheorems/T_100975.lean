module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingTheorems.T_100466

@[expose] public section

universe u

namespace DartLean

/-! # `T_100975` — semiprime ∧ Armendariz ∧ nil radical ⟹ semiprimitive

**Proof.**  The project's own argument; a search of the held Armendariz literature found no
statement of it.  The proof shows more: *a semiprime Armendariz ring has no nonzero nil two-sided
ideal* (`eq_bot_of_forall_isNilpotent`); the rule is the case `N = J(R)`.

1. Let `N` be a nil two-sided ideal, `a ∈ N` with `a² = 0`.  For every nilpotent `s`,
   Armendariz gives `a s a = 0` (`ArmendarizTwoPrimal.mul_mul_eq_zero_of_P_155`, from the
   factorisation `a(1 - s x) · (Σ sⁱxⁱ) a = 0` in `R[x]`).  So `a N a = 0`.
2. For `n ∈ N`, `(a n) r (a n) = a (n r) a · n = 0`, so `a n = 0` by semiprimeness; then
   `a r a = a (r a) = 0` for all `r`, so `a = 0`.
3. If `b ∈ N` with `b^(m+1) = 0` and `m ≥ 1`, then `c = b^m ∈ N` has `c² = 0`, so `c = 0`; induct.

Nil `J` cannot be dropped (DaRT's prime local Armendariz chain rings with non-nil `J`), and
semiprimeness cannot be dropped (`k[x]/(x²)` is Armendariz and local).
-/

namespace T_100975

variable {R : Type u} [Ring R]

/-- In a semiprime Armendariz ring, a square-zero element of a nil two-sided ideal is zero. -/
theorem eq_zero_of_mul_self_eq_zero (h11 : P_11 R) (h155 : P_155 R) (N : Ideal R)
    [N.IsTwoSided] (hnil : ∀ x ∈ N, IsNilpotent x) {a : R} (ha : a ∈ N) (ha2 : a * a = 0) :
    a = 0 := by
  have hana : ∀ n ∈ N, a * n * a = 0 := fun n hn =>
    ArmendarizTwoPrimal.mul_mul_eq_zero_of_P_155 h155 ha2 (hnil n hn)
  have han : ∀ n ∈ N, a * n = 0 := by
    intro n hn
    refine h11 (a * n) fun r => ?_
    have h := hana (n * r) (N.mul_mem_right r hn)
    calc a * n * r * (a * n) = a * (n * r) * a * n := by simp only [mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  refine h11 a fun r => ?_
  rw [mul_assoc]
  exact han (r * a) (N.mul_mem_left r ha)

/-- **A semiprime Armendariz ring has no nonzero nil two-sided ideal.** -/
theorem eq_bot_of_forall_isNilpotent (h11 : P_11 R) (h155 : P_155 R) (N : Ideal R)
    [N.IsTwoSided] (hnil : ∀ x ∈ N, IsNilpotent x) : N = ⊥ := by
  have key : ∀ m : ℕ, ∀ x ∈ N, x ^ m = 0 → x = 0 := by
    intro m
    induction m with
    | zero => intro x _ hx; rw [pow_zero] at hx; rw [← mul_one x, hx, mul_zero]
    | succ m ih =>
      intro x hx hxm
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hxm
      refine ih x hx (eq_zero_of_mul_self_eq_zero h11 h155 N hnil
        (Ideal.pow_mem_of_mem N hx m hm) ?_)
      have h2 : x ^ m * x ^ m = x ^ (m + 1) * x ^ (m - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h2, hxm, zero_mul]
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨m, hm⟩ := hnil x hx
  exact (Submodule.mem_bot R).mpr (key m x hx hm)

end T_100975

/-- **T_100975** (side codes `0 ∧ 0 ∧ 0 ⟹ 0`): *semiprime ∧ Armendariz ∧ nil radical ⟹
semiprimitive*. -/
@[dart_ring_theorem]
theorem T_100975 {R : Type u} [Ring R] : P_11 R ∧ P_155 R ∧ P_22 R → P_6 R :=
  fun ⟨h11, h155, h22⟩ => T_100975.eq_bot_of_forall_isNilpotent h11 h155 _ h22

end DartLean
