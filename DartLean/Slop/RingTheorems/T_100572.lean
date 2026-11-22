module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_151.Def
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

universe u

namespace DartLean

/-! # `T_100572` — finite ∧ reduced ⟹ periodic

**Proof.**  Elementary (no Wedderburn needed).  For `x` in a finite ring the powers `x ^ (i + 1)`
repeat, so `x ^ (m + p) = x ^ m` for some `m, p ≥ 1`, and then `x ^ (k + p) = x ^ k` for every
`k ≥ m`.  With `N = m * p`, `e = x ^ N` is idempotent (`x ^ (N + N) = x ^ N`), and
`(x - x e) ^ N = e (1 - e) ^ N = 0`.  Reducedness gives `x = x ^ (N + 1)` with `N + 1 > 1`.

"Reduced" cannot be dropped: `2 ∈ ℤ/4` has `2 ^ n = 0 ≠ 2` for `n > 1`.  Conversely every periodic
ring is reduced (already in DaRT), so for finite rings periodic ⟺ reduced.  A brief literature
search found no source stating this exact implication.
-/

variable {R : Type u} [Ring R]

namespace FiniteReducedPeriodic

theorem pow_add_mul_eq {x : R} {m p : ℕ} (h : x ^ (m + p) = x ^ m) (k j : ℕ) :
    x ^ (m + k + j * p) = x ^ (m + k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc x ^ (m + k + (j + 1) * p) = x ^ k * x ^ (m + p) * x ^ (j * p) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
      _ = x ^ (m + k + j * p) := by rw [h, ← pow_add, ← pow_add]; congr 1; ring
      _ = x ^ (m + k) := ih

/-- In a finite reduced ring every element satisfies `x ^ n = x` for some `n > 1`. -/
theorem exists_pow_eq_self [Finite R] [IsReduced R] (x : R) : ∃ n : ℕ, 1 < n ∧ x ^ n = x := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x ^ (i + 1))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  set m := a + 1
  set p := b - a
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hmp : x ^ (m + p) = x ^ m := by
    have : m + p = b + 1 := by omega
    rw [this]; exact he.symm
  set N := m * p
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp.ne')
  have hidem : x ^ N * x ^ N = x ^ N := by
    rw [← pow_add]
    have := pow_add_mul_eq hmp (N - m) m
    rwa [show m + (N - m) = N by
      have : m ≤ N := Nat.le_mul_of_pos_right m hp
      omega, show N + m * p = N + N from rfl] at this
  have hcomm : Commute x (1 - x ^ N) := (Commute.one_right x).sub_right (Commute.self_pow x N)
  have hnil : IsNilpotent (x - x ^ (N + 1)) := by
    refine ⟨N, ?_⟩
    have hz : x - x ^ (N + 1) = x * (1 - x ^ N) := by rw [mul_sub, mul_one, pow_succ']
    rw [hz, hcomm.mul_pow]
    obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [hk, pow_succ' (1 - x ^ (k + 1)), ← mul_assoc, ← hk, mul_sub, mul_one, hidem, sub_self,
      zero_mul]
  refine ⟨N + 1, by omega, ?_⟩
  exact (sub_eq_zero.mp (IsReduced.eq_zero _ hnil)).symm

end FiniteReducedPeriodic

/-- **T_100572**: *finite ∧ reduced ⟹ periodic.* -/
@[dart_ring_theorem]
theorem T_100572 : P_43 R ∧ P_10 R → P_151 R := by
  rintro ⟨hfin, hred⟩
  have : Finite R := hfin
  have : IsReduced R := hred
  exact FiniteReducedPeriodic.exists_pow_eq_self

end DartLean
