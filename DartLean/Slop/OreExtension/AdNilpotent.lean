module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Bound.Init

@[expose] public section

namespace DartLean

/-!
# Iterated inner derivations and the "order" filtration

For an `R`-algebra `A` and `t : A`, the inner derivation `ad t : p ↦ t * p - p * t` is an
`R`-linear map.  This file records the **iterated Leibniz rule in the `ad`-nilpotent range**:

* `adAlg_pow_mul_left` / `adAlg_pow_mul_right` — if one factor is `ad`-central, `ad ^ n` passes
  through it;
* `adAlg_pow_mul` — if `ad t ^ (m+1) p = 0` and `ad t ^ (n+1) q = 0` then
  `ad t ^ (m+n) (p * q) = (m+n).choose m • (ad t ^ m p * ad t ^ n q)`.

Only the single surviving term of the full Leibniz expansion is stated, which is exactly what a
"leading symbol is multiplicative" argument needs: `ad t` decreases the order of an element by one,
so on the associated graded piece the product of the two top symbols is picked out (up to the
nonzero binomial coefficient).  This is the engine behind `IsDomain` and `IsSimpleRing` for the
first Weyl algebra (`DartLean.R_66`).
-/

section

variable (R : Type*) {A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The inner derivation `ad t : p ↦ t * p - p * t`, as an `R`-linear map. -/
def adAlg (t : A) : A →ₗ[R] A := LinearMap.mulLeft R t - LinearMap.mulRight R t

variable {R}

@[simp]
theorem adAlg_apply (t p : A) : adAlg R t p = t * p - p * t := rfl

/-- `ad t` is a derivation. -/
theorem adAlg_mul (t p q : A) : adAlg R t (p * q) = adAlg R t p * q + p * adAlg R t q := by
  simp only [adAlg_apply, sub_mul, mul_sub, mul_assoc]
  abel

theorem adAlg_pow_succ_apply (t : A) (n : ℕ) (p : A) :
    ((adAlg R t) ^ (n + 1)) p = ((adAlg R t) ^ n) (adAlg R t p) := by
  rw [pow_succ, mul_apply_eq_comp]

/-- If `p` commutes with `t`, iterated `ad t` passes through `p` on the left. -/
theorem adAlg_pow_mul_left {t p : A} (hp : adAlg R t p = 0) (n : ℕ) (q : A) :
    ((adAlg R t) ^ n) (p * q) = p * ((adAlg R t) ^ n) q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [adAlg_pow_succ_apply, adAlg_mul, hp, zero_mul, zero_add, ih, ← adAlg_pow_succ_apply]

/-- If `q` commutes with `t`, iterated `ad t` passes through `q` on the right. -/
theorem adAlg_pow_mul_right {t q : A} (hq : adAlg R t q = 0) (m : ℕ) (p : A) :
    ((adAlg R t) ^ m) (p * q) = ((adAlg R t) ^ m) p * q := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [adAlg_pow_succ_apply, adAlg_mul, hq, mul_zero, add_zero, ih, ← adAlg_pow_succ_apply]

private theorem adAlg_pow_mul_aux (t : A) (N : ℕ) :
    ∀ m n : ℕ, m + n = N → ∀ p q : A, ((adAlg R t) ^ (m + 1)) p = 0 →
      ((adAlg R t) ^ (n + 1)) q = 0 →
      ((adAlg R t) ^ N) (p * q) =
        (N.choose m : R) • (((adAlg R t) ^ m) p * ((adAlg R t) ^ n) q) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rintro m n rfl p q hp hq
    match m, n with
    | 0, n =>
      have hp' : adAlg R t p = 0 := by simpa using hp
      simp [adAlg_pow_mul_left hp']
    | (m + 1), 0 =>
      have hq' : adAlg R t q = 0 := by simpa using hq
      simp [adAlg_pow_mul_right hq']
    | (m + 1), (n + 1) =>
      have hN : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      have hlt : m + n + 1 < m + 1 + (n + 1) := by omega
      have hp2 : ((adAlg R t) ^ (m + 1)) (adAlg R t p) = 0 := by
        rw [← adAlg_pow_succ_apply]; exact hp
      have hq2 : ((adAlg R t) ^ (n + 1)) (adAlg R t q) = 0 := by
        rw [← adAlg_pow_succ_apply]; exact hq
      have h1 := ih (m + n + 1) hlt m (n + 1) (by omega) (adAlg R t p) q hp2 hq
      have h2 := ih (m + n + 1) hlt (m + 1) n (by omega) p (adAlg R t q) hp hq2
      rw [← adAlg_pow_succ_apply] at h1
      rw [← adAlg_pow_succ_apply] at h2
      have hL : ((adAlg R t) ^ (m + 1 + (n + 1))) (p * q) =
          ((m + n + 1).choose m : R) •
              (((adAlg R t) ^ (m + 1)) p * ((adAlg R t) ^ (n + 1)) q) +
            ((m + n + 1).choose (m + 1) : R) •
              (((adAlg R t) ^ (m + 1)) p * ((adAlg R t) ^ (n + 1)) q) := by
        conv_lhs => rw [hN, adAlg_pow_succ_apply, adAlg_mul]
        rw [map_add, h1, h2]
      have hc : (m + 1 + (n + 1)).choose (m + 1)
          = (m + n + 1).choose m + (m + n + 1).choose (m + 1) := by
        rw [hN]; exact Nat.choose_succ_succ _ _
      rw [hL, ← add_smul, ← Nat.cast_add, hc]

/-- **Iterated Leibniz rule, top term.**  If `ad t` kills `p` after `m + 1` steps and `q` after
`n + 1` steps, then applying `ad t` exactly `m + n` times to `p * q` leaves only the single term
`(m+n).choose m • (ad t ^ m p * ad t ^ n q)`. -/
theorem adAlg_pow_mul (t : A) (m n : ℕ) (p q : A) (hp : ((adAlg R t) ^ (m + 1)) p = 0)
    (hq : ((adAlg R t) ^ (n + 1)) q = 0) :
    ((adAlg R t) ^ (m + n)) (p * q) =
      ((m + n).choose m : R) • (((adAlg R t) ^ m) p * ((adAlg R t) ^ n) q) :=
  adAlg_pow_mul_aux t (m + n) m n rfl p q hp hq

end

end DartLean
