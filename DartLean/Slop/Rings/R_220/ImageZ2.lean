module

public import DartLean.Slop.Rings.R_220.Def
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

namespace R_220

/-! # `ℤ₂` is a quotient of the necklace ring

`λ x = lim_k ψ_{2^k}(x)` is a ring map `R_220 → ℤ₂`: the ghost coordinates along the powers of `2`
are compatible modulo `2^k` (`ψ_prime_pow_congr`), so `PadicInt.lift` applies. It is surjective:
an element supported on the powers of `2` has `ψ_{2^n} = ∑_{j ≤ n} 2^j c_j`, and the `c_j` can be
read off from the approximations `appr z j` of a target `z`.

So `RING_000084` (`ℤ₂`) is an image of `RING_000220`. Since being a Jacobson ring passes to quotients
(`MP_4_P_125`) and `ℤ₂` is not one, neither is `R_220`: this relation is the formal source of that
cell. (Varadarajan–Wehrhahn's ring `Ap(A)` and this limit along `p`-powers are the `p`-typical
part of the big Witt vectors.) -/

/-- An element supported on the powers of `p`, with coefficient `c j` at `p^j`. -/
def ppow (p : ℕ) (c : ℕ → ℤ) : R_220 :=
  fun m ↦ if (m : ℕ) = p ^ Nat.log p m then c (Nat.log p m) else 0

theorem coeff_ppow {p : ℕ} (hp : 1 < p) (c : ℕ → ℤ) (j : ℕ) : coeff (ppow p c) (p ^ j) = c j := by
  have h : 0 < p ^ j := pow_pos (by omega) j
  simp only [coeff, h, ↓reduceDIte]
  change (if p ^ j = p ^ Nat.log p (p ^ j) then c (Nat.log p (p ^ j)) else 0) = c j
  rw [Nat.log_pow hp]
  simp

/-- `ψ_{q^n}` of a `q`-power-supported element. -/
theorem ψ_ppow {q : ℕ+} (hp : (q : ℕ).Prime) (c : ℕ → ℤ) (n : ℕ) :
    ψ (q ^ n) (ppow q c) = ∑ j ∈ Finset.range (n + 1), ((q : ℕ) : ℤ) ^ j * c j := by
  rw [ψ_apply, ghost_apply, PNat.pow_coe, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]
  rw [coeff_ppow hp.one_lt]

/-- The compatible family `R_220 → ℤ/2^k`, `x ↦ ψ_{2^k}(x) mod 2^k`. -/
noncomputable def toZModTwoPow (k : ℕ) : R_220 →+* ZMod (2 ^ k) :=
  (Int.castRingHom (ZMod (2 ^ k))).comp (ψ (2 ^ k))

theorem toZModTwoPow_compat (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
    (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k₁))).comp (toZModTwoPow k₂) =
      toZModTwoPow k₁ := by
  ext x
  simp only [toZModTwoPow, RingHom.comp_apply, eq_intCast, map_intCast]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h := ψ_prime_pow_congr x (q := 2) Nat.prime_two hk
  have h' : ((2 : ℕ) : ℤ) ^ k₁ ∣ -(ψ (2 ^ k₂) x - ψ (2 ^ k₁) x) := h.neg_right
  rw [neg_sub] at h'
  exact_mod_cast h'

/-- `λ : R_220 →+* ℤ₂`, the limit of the ghost coordinates `ψ_{2^k}`. -/
noncomputable def toZ2 : R_220 →+* ℤ_[2] := PadicInt.lift toZModTwoPow_compat

theorem toZ2_surjective : Function.Surjective toZ2 := by
  intro z
  -- coefficient `c j = (appr z (j+1) − appr z j) / 2^j`, an integer
  set c : ℕ → ℤ := fun j ↦ (((z.appr (j + 1) : ℕ) : ℤ) - z.appr j) / 2 ^ j
  have hc : ∀ j, (2 : ℤ) ^ j * c j = (z.appr (j + 1) : ℤ) - z.appr j := fun j ↦ by
    refine Int.mul_ediv_cancel' ?_
    have h := PadicInt.dvd_appr_sub_appr z j (j + 1) (Nat.le_succ j)
    rw [← Nat.cast_sub (PadicInt.appr_mono z (Nat.le_succ j))]
    exact_mod_cast h
  refine ⟨ppow 2 c, (PadicInt.ext_of_toZModPow).mp fun n ↦ ?_⟩
  have hspec := congrArg (· (ppow 2 c)) (PadicInt.lift_spec toZModTwoPow_compat n)
  simp only [RingHom.comp_apply] at hspec
  rw [toZ2, hspec, toZModTwoPow, RingHom.comp_apply, eq_intCast]
  have hsum := ψ_ppow (q := 2) Nat.prime_two c n
  simp only [PNat.val_ofNat, Nat.cast_ofNat] at hsum
  rw [hsum, Finset.sum_congr rfl fun j _ ↦ hc j, Finset.sum_range_sub (fun j ↦ (z.appr j : ℤ))]
  have h0 : z.appr 0 = 0 := by have := PadicInt.appr_lt z 0; simpa using this
  rw [h0, Nat.cast_zero, sub_zero]
  change ((z.appr (n + 1) : ℤ) : ZMod (2 ^ n)) = (z.appr n : ZMod (2 ^ n))
  rw [show ((z.appr n : ℕ) : ZMod (2 ^ n)) = ((z.appr n : ℤ) : ZMod (2 ^ n)) by simp,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h := PadicInt.dvd_appr_sub_appr z n (n + 1) (Nat.le_succ n)
  have h' : ((2 ^ n : ℕ) : ℤ) ∣ (z.appr (n + 1) : ℤ) - z.appr n := by
    rw [← Nat.cast_sub (PadicInt.appr_mono z (Nat.le_succ n))]; exact_mod_cast h
  rw [← neg_sub]
  exact h'.neg_right

end R_220

end DartLean
