module

public import DartLean.Slop.Rings.R_221.Coord
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

/-! # Idempotents of `RING_000221` and `2 ∉ J`

The constant `2` lies outside the Jacobson radical; and `R_221.e k` (`k : ℕ`) is the indicator of
`{i | (i + 1) % 2 ^ (k + 1) = 2 ^ k}` (the indices whose `1`-indexed position has `2`-adic valuation
exactly `k`), an infinite family of nonzero pairwise orthogonal idempotents. -/

namespace R_221

/-- `2 ∉ J(R_221)`: `1 + 1 * 2 = 3` is not a unit. -/
theorem two_notMem_jacobson : (2 : R_221) ∉ Ring.jacobson R_221 := by
  intro h
  have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h) 1
  have h2 := Int.isUnit_iff.mp (isUnit_ev h1 0)
  simp only [map_add, map_one, map_mul, map_ofNat] at h2
  omega

/-- The indicator of `{i | (i + 1) % 2 ^ (k + 1) = 2 ^ k}`, periodic with period `2 ^ (k + 1)`. -/
def e (k : ℕ) : R_221 :=
  ⟨fun i ↦ if (i + 1) % 2 ^ (k + 1) = 2 ^ k then 1 else 0, 2 ^ (k + 1), by positivity,
    fun i ↦ by simp only [show i + 2 ^ (k + 1) + 1 = i + 1 + 2 ^ (k + 1) by omega,
      Nat.add_mod_right]⟩

theorem ev_e (k i : ℕ) :
    ev i (e k) = if (i + 1) % 2 ^ (k + 1) = 2 ^ k then 1 else 0 := rfl

theorem e_idem (k : ℕ) : IsIdempotentElem (e k) :=
  ext_ev fun i ↦ by rw [map_mul, ev_e]; split_ifs <;> simp

theorem e_ne_zero (k : ℕ) : e k ≠ 0 := fun h ↦ by
  have := congrArg (ev (2 ^ k - 1)) h
  rw [ev_e, map_zero, Nat.sub_add_cancel Nat.one_le_two_pow,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))] at this
  simp at this

theorem e_mul_e_of_lt {j k : ℕ} (hjk : j < k) : e j * e k = 0 :=
  eq_zero_of_ev fun i ↦ by
    rw [map_mul, ev_e, ev_e]
    by_cases hk : (i + 1) % 2 ^ (k + 1) = 2 ^ k
    · have hdvd : 2 ^ (j + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
      have h1 : (i + 1) % 2 ^ (j + 1) = 0 := by
        rw [← Nat.mod_mod_of_dvd _ hdvd, hk]
        exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
      have h2 : ¬ (0 : ℕ) = 2 ^ j := (Nat.two_pow_pos j).ne
      simp [h1, hk, h2]
    · simp [hk]

theorem e_orthogonal : OrthogonalIdempotents e where
  idem := e_idem
  ortho i j hij := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact e_mul_e_of_lt h
    · rw [mul_comm]; exact e_mul_e_of_lt h

end R_221

end DartLean
