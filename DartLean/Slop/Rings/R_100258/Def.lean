module

public import DartLean.Slop.RingProperties.P_157.Def
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

/-! # A UGP (strongly associate) ring whose power series ring is not UGP

Answers D. D. Anderson, M. Axtell, S. J. Forman, J. Stickles, *When are associates unit
multiples?*, Rocky Mountain J. Math. **34** (2004) 811–828, **Question 21** (p. 827) in the
negative.

The witness is the subring

  `W = {(a, f) ∈ ℤ × 𝔽₅^ℕ : f n = a mod 5 for all large n}`

of `ℤ × (ℕ → ZMod 5)`: "`ℤ` with its point `(5)` replaced by a convergent sequence of
`𝔽₅`-points".

* `W` is UGP.  If `a = r b` and `b = q a`, put `s = r.1` when `b.1 ≠ 0` (then `r.1 q.1 = 1`, so
  `s = ±1`) and `s = 1` when `b.1 = 0`, and correct `r.2` to `s` on the zero set of `b.2`.  This
  gives a unit `u` with `a = u b`.
* `W⟦X⟧` is not UGP.  Let `e n = (0, δₙ)` and `g = Σ e n Xⁿ`.  Then `h = (2, 2)` and
  `k = (3, 3)` satisfy `k h e n = e n`, since `6 = 1` in `𝔽₅`, so `g` and `h g` generate the same
  principal ideal.  If `g = u h g` with `u` a unit, then the `n`-th coordinate of the `Xⁿ`
  coefficient gives `2 · (u₀).2 n = 1` for every `n`.  But `u₀` is a unit, so `(u₀).2` is
  eventually `±1`, and `2 · (±1) ≠ 1` in `𝔽₅`. -/

namespace DartLean

namespace R_100258

open Filter

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The witness ring, as a subring of `ℤ × (ℕ → ZMod 5)`. -/
def S : Subring (ℤ × (ℕ → ZMod 5)) where
  carrier := {p | ∀ᶠ n in atTop, p.2 n = (p.1 : ZMod 5)}
  mul_mem' {p q} hp hq := by
    filter_upwards [hp, hq] with n hpn hqn
    simp [hpn, hqn]
  one_mem' := by simp
  add_mem' {p q} hp hq := by
    filter_upwards [hp, hq] with n hpn hqn
    simp [hpn, hqn]
  zero_mem' := by simp
  neg_mem' {p} hp := by
    filter_upwards [hp] with n hpn
    simp [hpn]

/-- The witness ring `W`. -/
abbrev W : Type := S

theorem mem_S {p : ℤ × (ℕ → ZMod 5)} : p ∈ S ↔ ∀ᶠ n in atTop, p.2 n = (p.1 : ZMod 5) :=
  Iff.rfl

/-- Units of `ℤ`, cast to `ZMod 5`, are their own inverses. -/
theorem cast_inv_of_sq_eq_one {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((s : ZMod 5))⁻¹ = (s : ZMod 5) := by
  rcases hs with rfl | rfl <;> simp

theorem cast_ne_zero_of_sq_eq_one {s : ℤ} (hs : s = 1 ∨ s = -1) : (s : ZMod 5) ≠ 0 := by
  rcases hs with rfl | rfl <;> decide

/-- A sufficient condition for a unit of `W`: `±1` in the `ℤ`-coordinate and nowhere zero. -/
theorem isUnit_of (x : W) (hs : x.val.1 = 1 ∨ x.val.1 = -1) (hf : ∀ n, x.val.2 n ≠ 0) :
    IsUnit x := by
  have hmem : ((x.val.1, fun n => (x.val.2 n)⁻¹) : ℤ × (ℕ → ZMod 5)) ∈ S := by
    have hx := x.property
    rw [mem_S] at hx ⊢
    filter_upwards [hx] with n hn
    rw [hn, cast_inv_of_sq_eq_one hs]
  refine IsUnit.of_mul_eq_one (⟨_, hmem⟩ : W) ?_
  apply Subtype.ext
  apply Prod.ext
  · change x.val.1 * x.val.1 = 1
    rcases hs with h | h <;> rw [h] <;> norm_num
  · funext n
    change x.val.2 n * (x.val.2 n)⁻¹ = 1
    exact ZMod.mul_inv_of_unit _ (hf n).isUnit

/-- The `ℤ`-coordinate as a ring hom. -/
def fstHom : W →+* ℤ := (RingHom.fst ℤ (ℕ → ZMod 5)).comp S.subtype

/-- The `n`-th `𝔽₅`-coordinate as a ring hom. -/
def evalHom (n : ℕ) : W →+* ZMod 5 :=
  (Pi.evalRingHom (fun _ : ℕ => ZMod 5) n).comp ((RingHom.snd ℤ (ℕ → ZMod 5)).comp S.subtype)

theorem fst_of_isUnit {x : W} (hx : IsUnit x) : x.val.1 = 1 ∨ x.val.1 = -1 :=
  Int.isUnit_iff.mp (hx.map fstHom)

/-- **`W` is UGP.** -/
theorem P_157_W : P_157.left W := by
  intro a b hab
  obtain ⟨r, hr⟩ : ∃ r : W, a = r * b := by
    have : a ∈ {x : W | ∃ r : W, x = r * a} := ⟨1, (one_mul a).symm⟩
    rw [hab] at this
    exact this
  obtain ⟨q, hq⟩ : ∃ q : W, b = q * a := by
    have : b ∈ {x : W | ∃ r : W, x = r * b} := ⟨1, (one_mul b).symm⟩
    rw [← hab] at this
    exact this
  -- coordinatewise forms of `a = r b`, `b = q a`
  have hr1 : a.val.1 = r.val.1 * b.val.1 := congrArg (fun x : W => x.val.1) hr
  have hr2 : ∀ n, a.val.2 n = r.val.2 n * b.val.2 n := fun n => congrArg (fun x : W => x.val.2 n) hr
  have hq1 : b.val.1 = q.val.1 * a.val.1 := congrArg (fun x : W => x.val.1) hq
  have hq2 : ∀ n, b.val.2 n = q.val.2 n * a.val.2 n := fun n => congrArg (fun x : W => x.val.2 n) hq
  classical
  let s : ℤ := if b.val.1 = 0 then 1 else r.val.1
  have hs : s = 1 ∨ s = -1 := by
    by_cases hb : b.val.1 = 0
    · simp [s, hb]
    · simp only [s, hb, ite_false]
      have h1 : q.val.1 * r.val.1 = 1 := by
        have : (q.val.1 * r.val.1) * b.val.1 = 1 * b.val.1 := by
          rw [one_mul, mul_assoc, ← hr1, ← hq1]
        exact mul_right_cancel₀ hb this
      exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ h1)
  let f : ℕ → ZMod 5 := fun n => if b.val.2 n = 0 then (s : ZMod 5) else r.val.2 n
  have hfmem : ((s, f) : ℤ × (ℕ → ZMod 5)) ∈ S := by
    have hrS := r.property
    have hbS := b.property
    rw [mem_S] at hrS hbS ⊢
    filter_upwards [hrS, hbS] with n hrn hbn
    simp only [f]
    split_ifs with h0
    · rfl
    · have hb : b.val.1 ≠ 0 := by
        intro hb
        exact h0 (by rw [hbn, hb]; simp)
      simp [s, hb, hrn]
  let u : W := ⟨(s, f), hfmem⟩
  refine ⟨u, isUnit_of u hs fun n => ?_, ?_⟩
  · change f n ≠ 0
    simp only [f]
    split_ifs with h0
    · exact cast_ne_zero_of_sq_eq_one hs
    · intro hrn
      apply h0
      rw [hq2, hr2, hrn]
      ring
  · apply Subtype.ext
    apply Prod.ext
    · change a.val.1 = s * b.val.1
      by_cases hb : b.val.1 = 0
      · rw [hr1, hb]; simp
      · simp [s, hb, hr1]
    · funext n
      change a.val.2 n = f n * b.val.2 n
      simp only [f]
      split_ifs with h0
      · rw [hr2, h0]; simp
      · exact hr2 n

/-- The idempotent `e n = (0, δₙ)`. -/
def e (n : ℕ) : W :=
  ⟨(0, Pi.single n 1), by
    rw [mem_S]
    filter_upwards [eventually_gt_atTop n] with m hm
    simp [hm.ne']⟩

/-- `h = (2, 2)`. -/
def h : W := ⟨(2, fun _ => 2), by rw [mem_S]; simp⟩

/-- `k = (3, 3)`. -/
def k : W := ⟨(3, fun _ => 3), by rw [mem_S]; simp⟩

theorem evalHom_e (n m : ℕ) : evalHom n (e m) = if n = m then 1 else 0 := by
  change (Pi.single m (1 : ZMod 5) : ℕ → ZMod 5) n = _
  simp [Pi.single_apply]

theorem k_mul_h_mul_e (n : ℕ) : k * h * e n = e n := by
  apply Subtype.ext
  apply Prod.ext
  · change (3 : ℤ) * 2 * 0 = 0
    simp
  · funext m
    change (3 : ZMod 5) * 2 * (Pi.single n 1 : ℕ → ZMod 5) m = (Pi.single n 1 : ℕ → ZMod 5) m
    have : (3 : ZMod 5) * 2 = 1 := by decide
    rw [this, one_mul]

open PowerSeries

/-- `g = Σ e n Xⁿ`. -/
noncomputable def g : PowerSeries W := PowerSeries.mk e

theorem kh_g : C (k * h) * g = g := by
  ext n : 1
  rw [coeff_C_mul, g, coeff_mk, k_mul_h_mul_e]

/-- **`W⟦X⟧` is not UGP.** -/
theorem not_P_157_powerSeries_W : ¬ P_157.left (PowerSeries W) := by
  intro hP
  have hset : {x : PowerSeries W | ∃ r, x = r * g} = {x | ∃ r, x = r * (C h * g)} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r * C k, ?_⟩
      rw [mul_assoc, ← mul_assoc (C k), ← map_mul, kh_g]
    · rintro ⟨r, rfl⟩
      exact ⟨r * C h, by rw [mul_assoc]⟩
  obtain ⟨u, hu, hgu⟩ := hP g (C h * g) hset
  -- read off the `n`-th coordinate of the `Xⁿ` coefficient
  have key : ∀ n, evalHom n (constantCoeff u) * 2 = 1 := by
    intro n
    have hc := congrArg (fun p => evalHom n (coeff n p)) hgu
    simp only [g, coeff_mk, evalHom_e, ite_true] at hc
    rw [coeff_mul, map_sum, Finset.sum_eq_single (0, n)] at hc
    · simp only [coeff_C_mul, coeff_mk, map_mul, evalHom_e, coeff_zero_eq_constantCoeff_apply,
        ite_true, mul_one] at hc
      rw [hc]
      rfl
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hj : j ≠ n := by
        intro hj
        apply hne
        simp only at hij
        rw [Prod.ext_iff]
        constructor <;> simp <;> omega
      rw [coeff_C_mul, coeff_mk, map_mul, map_mul, evalHom_e]
      simp [Ne.symm hj]
    · intro h0
      exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h0
  have hu0 : IsUnit (constantCoeff u) := hu.map _
  have hs := fst_of_isUnit hu0
  obtain ⟨n, hn⟩ := (mem_S.mp (constantCoeff u).property).exists
  have := key n
  change (constantCoeff u).val.2 n * 2 = 1 at this
  rw [hn] at this
  rcases hs with h1 | h1 <;> rw [h1] at this <;> revert this <;> decide

end R_100258

end DartLean
