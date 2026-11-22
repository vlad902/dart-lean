module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Ring.Action.Basic

@[expose] public section

namespace DartLean

/-! # Specker's lemma: `ℤ` is slender against sequences

For any additive commutative group `G`, an additive homomorphism `φ : (ℕ → G) →+ ℤ` that kills
every finitely supported sequence is zero.

*Proof.* For each `n` write `1 = a n * 2 ^ n + b n * 3 ^ n`.  Then
`x = (a n * 2 ^ n • x n)_n + (b n * 3 ^ n • x n)_n`.  Modulo finitely supported sequences the
first summand is divisible by `2 ^ m` for every `m`, so its `φ`-value is divisible by every `2 ^ m`
and hence `0`; the same with `3`.

Used for `R_58` (no anti-automorphism). -/

namespace Specker

variable {G : Type*} [AddCommGroup G]

/-- `φ` kills every sequence vanishing from `m` on, if it kills every `Pi.single`. -/
theorem map_eq_zero_of_eventually_zero (φ : (ℕ → G) →+ ℤ)
    (h : ∀ n (g : G), φ (Pi.single n g) = 0) :
    ∀ (m : ℕ) (x : ℕ → G), (∀ n, m ≤ n → x n = 0) → φ x = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have : x = 0 := funext fun n => hx n (Nat.zero_le n)
    rw [this, map_zero]
  | succ m ih =>
    intro x hx
    have hsplit : x = Pi.single m (x m) + (x - Pi.single m (x m)) :=
      (add_sub_cancel _ _).symm
    rw [hsplit, map_add, h, zero_add]
    refine ih _ fun n hn => ?_
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp
    · simp [hx n hlt, hlt.ne']

/-- An integer divisible by every power of `p ≥ 2` is zero. -/
theorem int_eq_zero_of_forall_pow_dvd {p : ℕ} (hp : 2 ≤ p) {k : ℤ}
    (hk : ∀ m : ℕ, ((p : ℤ) ^ m) ∣ k) : k = 0 := by
  have h := hk k.natAbs
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self (by omega)

/-- Modulo finitely supported sequences, `(c n * p ^ n • x n)_n` is divisible by every `p ^ m`,
so `φ` kills it. -/
theorem map_pow_smul_eq_zero (φ : (ℕ → G) →+ ℤ) (h : ∀ n (g : G), φ (Pi.single n g) = 0)
    {p : ℕ} (hp : 2 ≤ p) (c : ℕ → ℤ) (x : ℕ → G) :
    φ (fun n => (c n * (p : ℤ) ^ n) • x n) = 0 := by
  refine int_eq_zero_of_forall_pow_dvd hp fun m => ?_
  set w : ℕ → G := fun n => if n < m then 0 else (c n * (p : ℤ) ^ (n - m)) • x n
  set t : ℕ → G := fun n => if n < m then (c n * (p : ℤ) ^ n) • x n else 0
  have hsplit : (fun n => (c n * (p : ℤ) ^ n) • x n) = t + ((p : ℤ) ^ m) • w := by
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, t, w]
    split_ifs with hn
    · simp
    · rw [zero_add, ← mul_zsmul]
      congr 1
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (not_lt.mp hn)]
  rw [hsplit, map_add, map_zsmul,
    map_eq_zero_of_eventually_zero φ h m t fun n hn => by simp [t, not_lt.mpr hn], zero_add,
    smul_eq_mul]
  exact dvd_mul_right _ _

/-- **Specker's lemma.** A homomorphism `(ℕ → G) →+ ℤ` killing every `Pi.single` is zero. -/
theorem eq_zero (φ : (ℕ → G) →+ ℤ) (h : ∀ n (g : G), φ (Pi.single n g) = 0) : φ = 0 := by
  have hcop : ∀ n : ℕ, IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ n) := fun n =>
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr rfl)
  choose a b hab using hcop
  ext x
  have hx : x = (fun n => (a n * ((2 : ℕ) : ℤ) ^ n) • x n) +
      (fun n => (b n * ((3 : ℕ) : ℤ) ^ n) • x n) := by
    funext n
    simp only [Pi.add_apply]
    push_cast
    rw [← add_zsmul, hab n, one_zsmul]
  rw [AddMonoidHom.zero_apply, hx, map_add, map_pow_smul_eq_zero φ h (by norm_num),
    map_pow_smul_eq_zero φ h (by norm_num), add_zero]

end Specker

end DartLean
