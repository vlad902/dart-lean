module

public import DartLean.Slop.Rings.R_31.BergmanTranslation
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DartLean

open Set Filter Topology

/-! # An explicit element of Bergman's group `G` with fixed points

`DartLean/Slop/Rings/R_31/BergmanTranslation.lean` supplies the rational translations `x ↦ x + q` inside
Chatters–Hajarnavis' countable group `G ≤ W`.  Those have **no fixed points**, so no power of one
of them stays inside `T`; every ring element they produce is nilpotent in `R = KS/cKS`.

This file supplies the complementary explicit generator

  `bump x = x + (1 + cos 2πx)/7`,

whose "Fourier part" `g(x) = 1/7 + (1/7) cos 2πx` is a genuine (degree-`1`, rational) truncated
Fourier series, and whose defining feature is that **`g ≥ 0` with zeros exactly at `x ∈ ℤ + ½`**.
Hence `bump x ≥ x` everywhere, with equality exactly on `ℤ + ½`.  Conjugating by a rational
translation (`bumpAt q`) moves the fixed-point set to `ℤ + ½ + q`, which is dense in `ℝ`, and
iterating `bumpAt q` pushes any point up to — but never past — the fixed point above it
(`exists_pow_apply_gt`).

This is what replaces Chatters–Hajarnavis' appeal to the *density of `G` in `W`* (p. 29) for the
one purpose of producing **non-nilpotent** elements of `T` with value at `p` arbitrarily close to
`p + 1`: their density argument is an approximation statement about `W`, while the conjugates
`bumpAt q` are an explicit countable family that already does this job.

The constant `1/7` is chosen so that `2π/7 < 1`, which is exactly what makes
`bump' = 1 - (2π/7) sin 2πx` positive.
-/

namespace AnalyticTrans

/-- The Fourier part of `bump`: `g(x) = (1 + cos 2πx)/7`, a nonnegative degree-`1` truncated
Fourier series with rational coefficients, vanishing exactly on `ℤ + ½`. -/
noncomputable def bumpFun (x : ℝ) : ℝ := (1 + Real.cos (2 * Real.pi * x)) / 7

theorem bumpFun_nonneg (x : ℝ) : 0 ≤ bumpFun x := by
  have := Real.neg_one_le_cos (2 * Real.pi * x)
  rw [bumpFun]
  linarith

theorem bumpFun_le (x : ℝ) : bumpFun x ≤ 2 / 7 := by
  have := Real.cos_le_one (2 * Real.pi * x)
  rw [bumpFun]
  linarith

/-- `bumpFun` vanishes exactly at the half-integers. -/
theorem bumpFun_eq_zero_iff {x : ℝ} : bumpFun x = 0 ↔ ∃ k : ℤ, x = 1 / 2 + k := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [bumpFun, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have hcos : Real.cos (2 * Real.pi * x) = -1 := by linarith
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hcos
      refine ⟨k, ?_⟩
      have : 2 * Real.pi * x = Real.pi * (2 * k + 1) := by rw [← hk]; ring
      field_simp at this ⊢
      nlinarith [Real.pi_pos, this]
    · norm_num at h
  · rintro ⟨k, rfl⟩
    left
    have : 2 * Real.pi * (1 / 2 + (k : ℝ)) = Real.pi + k * (2 * Real.pi) := by ring
    rw [this, Real.cos_eq_neg_one_iff.2 ⟨k, rfl⟩]
    ring

theorem bumpFun_pos_of_notMem {x : ℝ} (hx : ∀ k : ℤ, x ≠ 1 / 2 + k) : 0 < bumpFun x :=
  lt_of_le_of_ne (bumpFun_nonneg x) fun h =>
    (bumpFun_eq_zero_iff.1 h.symm).elim fun k hk => hx k hk

theorem bumpFun_add_one (x : ℝ) : bumpFun (x + 1) = bumpFun x := by
  rw [bumpFun, bumpFun, show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

theorem hasDerivAt_bumpFun (x : ℝ) :
    HasDerivAt (fun y => y + bumpFun y)
      (1 + -Real.sin (2 * Real.pi * x) * (2 * Real.pi) / 7) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun y : ℝ => Real.cos (2 * Real.pi * y))
      (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x h1
  have h3 : HasDerivAt bumpFun (-Real.sin (2 * Real.pi * x) * (2 * Real.pi) / 7) x :=
    (h2.const_add (1 : ℝ)).div_const 7
  exact (hasDerivAt_id' (x := x)).add h3

theorem analyticAt_bumpFun (x : ℝ) : AnalyticAt ℝ (fun y => y + bumpFun y) x := by
  have hcos : AnalyticAt ℝ (fun y : ℝ => Real.cos (2 * Real.pi * y)) x :=
    Real.analyticAt_cos.comp (analyticAt_const.fun_mul analyticAt_id)
  have hb : AnalyticAt ℝ bumpFun x := (analyticAt_const.fun_add hcos).div_const
  exact analyticAt_id.fun_add hb

/-- **The bump generator** `bump x = x + (1 + cos 2πx)/7`, an element of `W`. -/
noncomputable def bump : AnalyticTrans where
  toFun x := x + bumpFun x
  analyticAt' := analyticAt_bumpFun
  deriv_pos' x := by
    rw [(hasDerivAt_bumpFun x).deriv]
    have h4 : Real.sin (2 * Real.pi * x) ≤ 1 := Real.sin_le_one _
    have h5 : -1 ≤ Real.sin (2 * Real.pi * x) := Real.neg_one_le_sin _
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [h4, h5, hpi, hpi']
  surjective' y := by
    have hcont : Continuous (fun x : ℝ => x + bumpFun x) := by
      have hb : Continuous (fun x : ℝ => bumpFun x) := by
        unfold bumpFun
        fun_prop
      exact continuous_id.add hb
    have hle : (y - 1) + bumpFun (y - 1) ≤ y := by
      have := bumpFun_le (y - 1); linarith
    have hge : y ≤ y + bumpFun y := by have := bumpFun_nonneg y; linarith
    have hsub : Icc ((y - 1) + bumpFun (y - 1)) (y + bumpFun y)
        ⊆ (fun x : ℝ => x + bumpFun x) '' Icc (y - 1) y :=
      intermediate_value_Icc (by linarith) hcont.continuousOn
    obtain ⟨x, -, hx⟩ := hsub ⟨hle, hge⟩
    exact ⟨x, hx⟩
  map_add_one' x := by rw [bumpFun_add_one]; ring

@[simp] theorem bump_apply (x : ℝ) : bump x = x + bumpFun x := rfl

theorem le_bump (x : ℝ) : x ≤ bump x := by
  rw [bump_apply]; linarith [bumpFun_nonneg x]

theorem lt_bump {x : ℝ} (hx : ∀ k : ℤ, x ≠ 1 / 2 + k) : x < bump x := by
  rw [bump_apply]; linarith [bumpFun_pos_of_notMem hx]

theorem bump_half : bump (1 / 2) = 1 / 2 := by
  rw [bump_apply, bumpFun_eq_zero_iff.2 ⟨0, by norm_num⟩, add_zero]

/-- `bump` is one of Chatters–Hajarnavis' generators of `G`: its displacement is the truncated
Fourier series with `n = 1`, `a₀ = a₁ = 1/7`, `b₀ = b₁ = 0`. -/
theorem bumpFun_mem_F : bumpFun ∈ F := by
  refine ⟨1, ![1 / 7, 1 / 7], ![0, 0], ?_⟩
  funext x
  rw [fourierSum, Fin.sum_univ_succ, Fin.sum_univ_one]
  norm_num [bumpFun]
  ring

theorem bump_mem_bergmanGen : bump ∈ BergmanGen :=
  ⟨bumpFun, bumpFun_mem_F, fun _ => rfl⟩

theorem bump_mem_bergmanG : bump ∈ BergmanG := Subgroup.subset_closure bump_mem_bergmanGen

/-! ### Conjugates of `bump` by rational translations -/

theorem shift_inv (r : ℝ) : (shift r)⁻¹ = shift (-r) := by
  refine inv_eq_of_mul_eq_one_right (ext fun x => ?_)
  rw [mul_apply, shift_apply, shift_apply, one_apply]
  ring

/-- `bumpAt q = (x ↦ x + q) ∘ bump ∘ (x ↦ x - q)`: an element of `G` whose fixed points are
exactly `ℤ + ½ + q`. -/
noncomputable def bumpAt (q : ℚ) : AnalyticTrans := shift (q : ℝ) * bump * (shift (q : ℝ))⁻¹

theorem bumpAt_apply (q : ℚ) (x : ℝ) : bumpAt q x = bump (x - (q : ℝ)) + (q : ℝ) := by
  rw [bumpAt, shift_inv, mul_apply, mul_apply, shift_apply, shift_apply, ← sub_eq_add_neg]

theorem bumpAt_mem_bergmanG (q : ℚ) : bumpAt q ∈ BergmanG :=
  mul_mem (mul_mem (shift_mem_bergmanG q) bump_mem_bergmanG) (inv_mem (shift_mem_bergmanG q))

theorem bumpAt_fixed (q : ℚ) : bumpAt q (1 / 2 + (q : ℝ)) = 1 / 2 + (q : ℝ) := by
  rw [bumpAt_apply, add_sub_cancel_right, bump_half]

/-- Off its fixed-point set, `bumpAt q` moves points strictly up. -/
theorem lt_bumpAt {q : ℚ} {x : ℝ} (hx : ∀ k : ℤ, x ≠ 1 / 2 + (q : ℝ) + k) : x < bumpAt q x := by
  rw [bumpAt_apply]
  have h : x - (q : ℝ) < bump (x - (q : ℝ)) := by
    refine lt_bump fun k hk => hx k ?_
    have := hk
    linarith
  linarith

/-- On the open interval of length `1` below the fixed point `z = ½ + q`, `bumpAt q` moves points
strictly up. -/
theorem lt_bumpAt_of_mem_Ioo {q : ℚ} {x : ℝ} (h1 : 1 / 2 + (q : ℝ) - 1 < x)
    (h2 : x < 1 / 2 + (q : ℝ)) : x < bumpAt q x := by
  refine lt_bumpAt fun k hk => ?_
  -- `x = ½ + q + k` with `-1 < k < 0` is impossible.
  have hk1 : (-1 : ℝ) < (k : ℝ) := by rw [hk] at h1; linarith
  have hk2 : (k : ℝ) < 0 := by rw [hk] at h2; linarith
  have : (-1 : ℤ) < k := by exact_mod_cast hk1
  have : k < 0 := by exact_mod_cast hk2
  omega

/-! ### Iterating towards the fixed point -/

/-- The orbit of a point below a fixed point `z` never reaches `z`. -/
theorem pow_apply_lt {w : AnalyticTrans} {z p : ℝ} (hz : w z = z) (hp : p < z) (n : ℕ) :
    (w ^ n) p < z := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
      have : (w ^ (n + 1)) p = w ((w ^ n) p) := by
        rw [pow_succ']
        rfl
      rw [this, ← hz]
      exact AnalyticTrans.lt_iff_lt.mpr ih

/-- The orbit of a point in `(z - 1, z)` stays above its starting point. -/
theorem le_pow_apply {w : AnalyticTrans} {z p : ℝ} (hz : w z = z)
    (hmove : ∀ x, z - 1 < x → x < z → x < w x) (hp1 : z - 1 < p) (hp2 : p < z) (n : ℕ) :
    p ≤ (w ^ n) p := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hlt : (w ^ n) p < z := pow_apply_lt hz hp2 n
      have heq : (w ^ (n + 1)) p = w ((w ^ n) p) := by rw [pow_succ']; rfl
      rw [heq]
      exact ih.trans (le_of_lt (hmove _ (by linarith) hlt))

/-- The orbit of a point in `(z - 1, z)` is strictly increasing. -/
theorem pow_apply_strictMono {w : AnalyticTrans} {z p : ℝ} (hz : w z = z)
    (hmove : ∀ x, z - 1 < x → x < z → x < w x) (hp1 : z - 1 < p) (hp2 : p < z) :
    StrictMono (fun n : ℕ => (w ^ n) p) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hlt : (w ^ n) p < z := pow_apply_lt hz hp2 n
  have hge : p ≤ (w ^ n) p := le_pow_apply hz hmove hp1 hp2 n
  have heq : (w ^ (n + 1)) p = w ((w ^ n) p) := by rw [pow_succ']; rfl
  rw [heq]
  exact hmove _ (by linarith) hlt

/-- **The orbit converges to the fixed point.**  If `z` is a fixed point of `w`, `w` moves every
point of `(z - 1, z)` strictly up, and `p ∈ (z - 1, z)`, then the orbit `wⁿ p` eventually passes
any `a < z`. -/
theorem exists_pow_apply_gt {w : AnalyticTrans} {z p : ℝ} (hz : w z = z)
    (hmove : ∀ x, z - 1 < x → x < z → x < w x) (hp1 : z - 1 < p) (hp2 : p < z)
    {a : ℝ} (ha : a < z) : ∃ n : ℕ, a < (w ^ n) p := by
  by_contra hcon
  push Not at hcon
  set u : ℕ → ℝ := fun n => (w ^ n) p with hu
  have hlt : ∀ n, u n < z := fun n => pow_apply_lt hz hp2 n
  have hsucc : ∀ n, u (n + 1) = w (u n) := by
    intro n
    simp only [hu]
    rw [pow_succ']
    rfl
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hgt : p ≤ u n := by
      induction n with
      | zero => simp [hu]
      | succ n ih =>
          refine ih.trans (le_of_lt ?_)
          rw [hsucc n]
          exact hmove _ (by linarith) (hlt n)
    rw [hsucc n]
    exact le_of_lt (hmove _ (by linarith) (hlt n))
  have hple : ∀ n, p ≤ u n := fun n => by simpa [hu] using hmono (Nat.zero_le n)
  have hbdd : BddAbove (Set.range u) := ⟨a, by rintro _ ⟨n, rfl⟩; exact hcon n⟩
  have htend : Tendsto u atTop (𝓝 (⨆ n, u n)) := tendsto_atTop_ciSup hmono hbdd
  set L : ℝ := ⨆ n, u n with hL
  have hLa : L ≤ a := ciSup_le hcon
  have hLp : p ≤ L := le_ciSup_of_le hbdd 0 (by simp [hu])
  -- `L` is a fixed point of `w`, but it lies strictly inside `(z - 1, z)`.
  have hcont : Continuous (w : ℝ → ℝ) := w.continuous
  have h1 : Tendsto (fun n => w (u n)) atTop (𝓝 (w L)) := (hcont.tendsto L).comp htend
  have h2 : Tendsto (fun n => u (n + 1)) atTop (𝓝 L) := htend.comp (tendsto_add_atTop_nat 1)
  have h3 : w L = L := by
    refine tendsto_nhds_unique ?_ h2
    simpa [hsucc] using h1
  have := hmove L (by linarith) (by linarith)
  rw [h3] at this
  exact lt_irrefl _ this

end AnalyticTrans

end DartLean
