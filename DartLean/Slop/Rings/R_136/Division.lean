module

public import DartLean.Slop.Rings.R_136.PowerSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Data.Finsupp.Fin

@[expose] public section

/-! # The Weierstrass division theorem for convergent power series

Variables are `z = (t, z')` with `t = z 0` and `z' = Fin.tail z`.

**Coefficient form** (`exists_division_of_small`, Grauert–Remmert's perturbation argument).  Fix
a polyradius `ρ` with `ρ 0 = τ`.  Division by `t^d` is exact and norm-controlled:
`b = divX d b · t^d + remX d b` with `‖divX d b‖ τ^d ≤ ‖b‖`, `‖remX d b‖ ≤ ‖b‖`, and
`remX d b` of `t`-degree `< d`.  If `a = t^d - h` with `‖h‖ ≤ τ^d / 2`, iterate
`g₀ = b`, `g_{j+1} = divX d (g_j) · h`: then `‖g_j‖ ≤ 2^{-j}‖b‖` and
`b = (∑ divX d g_j) · a + ∑ remX d g_j` coefficientwise.

**Analytic form** (`exists_division`).  If `F` is analytic at `0` and `t ↦ F(t, 0)` is not
identically zero near `0`, then there is `d` such that every `G` analytic at `0` is
`G = Q · F + ∑_{j < d} R_j(z') t^j` near `0`, with `Q`, `R_j` analytic at `0`.  Reduction:
`F(t,0) = t^d u(t)` with `u(0) ≠ 0`; replace `F` by `F / u(t)` (so `F(t, 0) = t^d`), expand `F`
and `G` as convergent series (`exists_series_of_analyticAt`), force the pure-`t` part of `F`'s
series to be exactly `t^d` (`pureFix`), choose the polyradius `(τ, cτ, …, cτ)` with `c` small so
that `‖t^d - F‖ ≤ τ^d / 2` (all terms of `t^d - F` involve `z'`), divide, and read the result
back as analytic functions (`analyticAt_ev`, `ev_mul`, `ev_slices`). -/

open Filter Topology ENNReal NNReal Finset

namespace DartLean

namespace R_136

theorem ne_top_of_mul_ne_top_of_ne_zero {x t : ℝ≥0∞} (h : x * t ≠ ∞) (ht : t ≠ 0) : x ≠ ∞ := by
  rintro rfl
  exact h (ENNReal.top_mul ht)

variable {k : ℕ}

/-! ### Norm estimates -/

theorem wnorm_add_le (ρ : Fin k → ℝ≥0) (a b : MvPowerSeries (Fin k) ℂ) :
    wnorm ρ (a + b) ≤ wnorm ρ a + wnorm ρ b := by
  rw [wnorm, wnorm, wnorm, ← tsum_add]
  refine tsum_le_tsum fun ν ↦ ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_left (eNorm_add_le _ _) _

theorem wnorm_sub_le (ρ : Fin k → ℝ≥0) (a b : MvPowerSeries (Fin k) ℂ) :
    wnorm ρ (a - b) ≤ wnorm ρ a + wnorm ρ b := by
  rw [wnorm, wnorm, wnorm, ← tsum_add]
  refine tsum_le_tsum fun ν ↦ ?_
  rw [map_sub, ← add_mul]
  exact mul_le_mul_left (eNorm_sub_le) _

theorem wnorm_mul_le (ρ : Fin k → ℝ≥0) (a b : MvPowerSeries (Fin k) ℂ) :
    wnorm ρ (a * b) ≤ wnorm ρ a * wnorm ρ b := by
  classical
  set f : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) → ℝ≥0∞ := fun x ↦
    (‖MvPowerSeries.coeff x.1 a‖ₑ * wt ρ x.1) * (‖MvPowerSeries.coeff x.2 b‖ₑ * wt ρ x.2)
  calc wnorm ρ (a * b)
      ≤ ∑' ν, ∑ x ∈ antidiagonal ν, f x := by
        refine tsum_le_tsum fun ν ↦ ?_
        rw [MvPowerSeries.coeff_mul]
        refine (mul_le_mul_left (eNorm_sum_le _ _) _).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun x hx ↦ ?_
        rw [mem_antidiagonal] at hx
        simp only [f, ← hx, wt_add, ENNReal.coe_mul, eNorm_mul]
        exact le_of_eq (by ring)
    _ = ∑' x : (Fin k →₀ ℕ) × (Fin k →₀ ℕ), f x := by
        rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, tsum_sigma']
        refine tsum_congr fun ν ↦ ?_
        rw [← Finset.tsum_subtype]
        rfl
    _ = wnorm ρ a * wnorm ρ b := by
        rw [tsum_prod', wnorm, wnorm, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun ν ↦ ?_
        rw [← ENNReal.tsum_mul_left]

theorem wt_single (ρ : Fin k → ℝ≥0) (i : Fin k) (d : ℕ) : wt ρ (Finsupp.single i d) = ρ i ^ d := by
  classical
  simp [wt, Finsupp.single_apply, pow_ite]

theorem wnorm_monomial (ρ : Fin k → ℝ≥0) (ν : Fin k →₀ ℕ) :
    wnorm ρ (MvPowerSeries.monomial ν (1 : ℂ)) = wt ρ ν := by
  classical
  rw [wnorm, tsum_eq_single ν]
  · simp
  · intro μ hμ
    simp [MvPowerSeries.coeff_monomial, hμ]

/-- If a family of series has summable norms, each coefficient sequence is summable. -/
theorem summable_coeff_of_tsum_wnorm {ρ : Fin k → ℝ≥0} {x : ℕ → MvPowerSeries (Fin k) ℂ}
    (hx : ∑' j, wnorm ρ (x j) ≠ ∞) {ν : Fin k →₀ ℕ} (hν : wt ρ ν ≠ 0) :
    Summable fun j ↦ MvPowerSeries.coeff ν (x j) := by
  refine Summable.of_eNorm (ne_top_of_mul_ne_top_of_ne_zero (t := (wt ρ ν : ℝ≥0∞))
    (ne_top_of_le_ne_top hx ?_) (by exact_mod_cast hν))
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun j ↦ le_wnorm ρ (x j) ν

theorem wnorm_tsum_le {ρ : Fin k → ℝ≥0} (x : ℕ → MvPowerSeries (Fin k) ℂ) :
    wnorm ρ (fun ν ↦ ∑' j, MvPowerSeries.coeff ν (x j) : MvPowerSeries (Fin k) ℂ) ≤
      ∑' j, wnorm ρ (x j) := by
  simp only [wnorm, MvPowerSeries.coeff_apply]
  rw [tsum_comm]
  refine tsum_le_tsum fun ν ↦ ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left eNorm_tsum_le_tsum_eNorm _

/-! ### Division by `t^d` -/

variable {n : ℕ}

/-- The `t^d`-quotient: `ν ↦ b_{ν + d e₀}`. -/
noncomputable def divX (d : ℕ) (b : MvPowerSeries (Fin (n + 1)) ℂ) :
    MvPowerSeries (Fin (n + 1)) ℂ :=
  fun ν ↦ MvPowerSeries.coeff (ν + Finsupp.single 0 d) b

/-- The `t^d`-remainder: the terms of `t`-degree `< d`. -/
noncomputable def remX (d : ℕ) (b : MvPowerSeries (Fin (n + 1)) ℂ) :
    MvPowerSeries (Fin (n + 1)) ℂ :=
  fun ν ↦ if ν 0 < d then MvPowerSeries.coeff ν b else 0

theorem divX_mul_add_remX (d : ℕ) (b : MvPowerSeries (Fin (n + 1)) ℂ) :
    divX d b * MvPowerSeries.monomial (Finsupp.single 0 d) 1 + remX d b = b := by
  ext ν
  rw [map_add, MvPowerSeries.coeff_mul_monomial]
  by_cases h : Finsupp.single 0 d ≤ ν
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), mul_one]
    have hd : ¬ ν 0 < d := not_lt.2 (Finsupp.single_le_iff.1 h)
    simp only [divX, remX, MvPowerSeries.coeff_apply, hd, ite_false, add_zero]
    rw [tsub_add_cancel_of_le h]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_add]
    have hd : ν 0 < d := lt_of_not_ge fun h' ↦ h (Finsupp.single_le_iff.2 h')
    simp [remX, MvPowerSeries.coeff_apply, hd]

theorem coeff_remX_eq_zero (d : ℕ) (b : MvPowerSeries (Fin (n + 1)) ℂ) {ν : Fin (n + 1) →₀ ℕ}
    (hν : d ≤ ν 0) : MvPowerSeries.coeff ν (remX d b) = 0 := by
  simp [remX, MvPowerSeries.coeff_apply, not_lt.2 hν]

theorem wnorm_divX_mul_le (ρ : Fin (n + 1) → ℝ≥0) (d : ℕ) (b : MvPowerSeries (Fin (n + 1)) ℂ) :
    wnorm ρ (divX d b) * (ρ 0 : ℝ≥0∞) ^ d ≤ wnorm ρ b := by
  rw [wnorm, ← ENNReal.tsum_mul_right]
  refine le_trans (le_of_eq (tsum_congr fun ν ↦ ?_))
    (tsum_comp_le_tsum_of_injective (add_left_injective (Finsupp.single 0 d))
      (fun μ ↦ ‖MvPowerSeries.coeff μ b‖ₑ * (wt ρ μ : ℝ≥0∞)))
  rw [wt_add, wt_single, mul_assoc, ENNReal.coe_mul, ENNReal.coe_pow]
  rfl

theorem wnorm_remX_le (ρ : Fin (n + 1) → ℝ≥0) (d : ℕ) (b : MvPowerSeries (Fin (n + 1)) ℂ) :
    wnorm ρ (remX d b) ≤ wnorm ρ b := by
  refine tsum_le_tsum fun ν ↦ mul_le_mul_left ?_ _
  simp only [remX, MvPowerSeries.coeff_apply]
  split_ifs <;> simp

/-! ### The perturbation argument -/

/-- **Weierstrass division, coefficient form.**  If `a = t^d - h` with `‖h‖_ρ ≤ ρ₀^d / 2` (and
all `ρ i > 0`), every `b` of finite `ρ`-norm is `q a + r` with `q, r` of finite `ρ`-norm and `r`
of `t`-degree `< d`. -/
theorem exists_division_of_small {ρ : Fin (n + 1) → ℝ≥0} (hρ : ∀ i, 0 < ρ i) {d : ℕ}
    {a h : MvPowerSeries (Fin (n + 1)) ℂ} (hah : a + h = MvPowerSeries.monomial (Finsupp.single 0 d) 1)
    (hh : wnorm ρ h ≤ (ρ 0 : ℝ≥0∞) ^ d * 2⁻¹) {b : MvPowerSeries (Fin (n + 1)) ℂ}
    (hb : wnorm ρ b ≠ ∞) :
    ∃ q r : MvPowerSeries (Fin (n + 1)) ℂ, wnorm ρ q ≠ ∞ ∧ wnorm ρ r ≠ ∞ ∧
      (∀ ν : Fin (n + 1) →₀ ℕ, d ≤ ν 0 → MvPowerSeries.coeff ν r = 0) ∧ b = q * a + r := by
  classical
  set T : ℝ≥0∞ := (ρ 0 : ℝ≥0∞) ^ d
  have hT0 : T ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hρ 0).ne')
  have hwt : ∀ ν, wt ρ ν ≠ 0 := fun ν ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hρ i).ne'
  -- the iteration
  let g : ℕ → MvPowerSeries (Fin (n + 1)) ℂ := fun j ↦ Nat.rec b (fun _ x ↦ divX d x * h) j
  have hg0 : g 0 = b := rfl
  have hgs : ∀ j, g (j + 1) = divX d (g j) * h := fun _ ↦ rfl
  have hstep : ∀ x : MvPowerSeries (Fin (n + 1)) ℂ, wnorm ρ (divX d x * h) ≤ wnorm ρ x * 2⁻¹ := by
    intro x
    calc wnorm ρ (divX d x * h) ≤ wnorm ρ (divX d x) * wnorm ρ h := wnorm_mul_le ρ _ _
      _ ≤ wnorm ρ (divX d x) * (T * 2⁻¹) := mul_le_mul_right hh _
      _ = (wnorm ρ (divX d x) * T) * 2⁻¹ := by ring
      _ ≤ wnorm ρ x * 2⁻¹ := mul_le_mul_left (wnorm_divX_mul_le ρ d x) _
  have hgn : ∀ j, wnorm ρ (g j) ≤ wnorm ρ b * 2⁻¹ ^ j := by
    intro j
    induction j with
    | zero => simp [hg0]
    | succ j ih =>
      rw [hgs, pow_succ, ← mul_assoc]
      exact (hstep _).trans (mul_le_mul_left ih _)
  have hgeom : ∑' j : ℕ, wnorm ρ b * (2⁻¹ : ℝ≥0∞) ^ j ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top hb ENNReal.ofNat_ne_top
  have hgsum : ∑' j, wnorm ρ (g j) ≠ ∞ :=
    ne_top_of_le_ne_top hgeom (tsum_le_tsum hgn)
  have hqsum : ∑' j, wnorm ρ (divX d (g j)) ≠ ∞ := by
    refine ne_top_of_mul_ne_top_of_ne_zero (t := T) (ne_top_of_le_ne_top hgsum ?_) hT0
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun j ↦ wnorm_divX_mul_le ρ d _
  have hrsum : ∑' j, wnorm ρ (remX d (g j)) ≠ ∞ :=
    ne_top_of_le_ne_top hgsum (tsum_le_tsum fun j ↦ wnorm_remX_le ρ d _)
  set q : MvPowerSeries (Fin (n + 1)) ℂ := fun ν ↦ ∑' j, MvPowerSeries.coeff ν (divX d (g j))
  set r : MvPowerSeries (Fin (n + 1)) ℂ := fun ν ↦ ∑' j, MvPowerSeries.coeff ν (remX d (g j))
  refine ⟨q, r, ne_top_of_le_ne_top hqsum (wnorm_tsum_le _),
    ne_top_of_le_ne_top hrsum (wnorm_tsum_le _), fun ν hν ↦ ?_, ?_⟩
  · change ∑' j, MvPowerSeries.coeff ν (remX d (g j)) = 0
    simp [coeff_remX_eq_zero d _ hν]
  -- telescoping
  have htel : ∀ K, b = ∑ j ∈ range K, (divX d (g j) * a + remX d (g j)) + g K := by
    intro K
    induction K with
    | zero => simp [hg0]
    | succ K ih =>
      rw [ih, sum_range_succ, hgs]
      have := divX_mul_add_remX d (g K)
      rw [← hah] at this
      linear_combination (-1 : MvPowerSeries (Fin (n + 1)) ℂ) * this
  ext ν
  have hq : ∀ μ, Summable fun j ↦ MvPowerSeries.coeff μ (divX d (g j)) := fun μ ↦
    summable_coeff_of_tsum_wnorm hqsum (hwt μ)
  have hr : Summable fun j ↦ MvPowerSeries.coeff ν (remX d (g j)) :=
    summable_coeff_of_tsum_wnorm hrsum (hwt ν)
  have hqa : Summable fun j ↦ MvPowerSeries.coeff ν (divX d (g j) * a) := by
    simp_rw [MvPowerSeries.coeff_mul]
    exact summable_sum fun x _ ↦ (hq x.1).mul_right _
  have hlim : Tendsto (fun K ↦ ∑ j ∈ range K,
      (MvPowerSeries.coeff ν (divX d (g j) * a) + MvPowerSeries.coeff ν (remX d (g j))))
      atTop (𝓝 (MvPowerSeries.coeff ν b)) := by
    have h0 : Tendsto (fun K ↦ MvPowerSeries.coeff ν (g K)) atTop (𝓝 0) :=
      (summable_coeff_of_tsum_wnorm hgsum (hwt ν)).tendsto_atTop_zero
    have := (tendsto_const_nhds (x := MvPowerSeries.coeff ν b)).sub h0
    rw [sub_zero] at this
    refine this.congr fun K ↦ ?_
    conv_lhs => rw [htel K]
    simp [map_sum]
  have hsum := (hqa.add hr).hasSum.tendsto_sum_nat
  rw [tendsto_nhds_unique hlim hsum, (hqa.tsum_add hr), map_add]
  congr 1
  rw [MvPowerSeries.coeff_mul]
  simp_rw [MvPowerSeries.coeff_mul]
  rw [Summable.tsum_finsetSum fun x _ ↦ (hq x.1).mul_right _]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [_root_.tsum_mul_right]
  rfl

/-! ### Reading coefficient identities back as functions -/

theorem ev_sub {k : ℕ} {ρ : Fin k → ℝ≥0} {z : Fin k → ℂ} {a b : MvPowerSeries (Fin k) ℂ}
    (ha : wnorm ρ a ≠ ∞) (hb : wnorm ρ b ≠ ∞) (hz : ∀ i, ‖z i‖₊ ≤ ρ i) :
    ev (a - b) z = ev a z - ev b z := by
  simp only [ev, map_sub, sub_mul]
  exact (summable_term ha hz).tsum_sub (summable_term hb hz)

theorem mon_single {k : ℕ} (i : Fin k) (d : ℕ) (z : Fin k → ℂ) :
    mon (Finsupp.single i d) z = z i ^ d := by
  classical
  simp [mon, Finsupp.single_apply, pow_ite]

theorem ev_monomial {k : ℕ} (ν : Fin k →₀ ℕ) (z : Fin k → ℂ) :
    ev (MvPowerSeries.monomial ν (1 : ℂ)) z = mon ν z := by
  classical
  rw [ev, tsum_eq_single ν]
  · simp
  · intro μ hμ
    simp [MvPowerSeries.coeff_monomial, hμ]

/-- The `j`-th `t`-slice of a series: the series in `z'` of the coefficients of `t^j`. -/
noncomputable def slice (j : ℕ) (r : MvPowerSeries (Fin (n + 1)) ℂ) : MvPowerSeries (Fin n) ℂ :=
  fun ν ↦ MvPowerSeries.coeff (Finsupp.cons j ν) r

theorem wt_const_cons (s : ℝ≥0) (j : ℕ) (ν : Fin n →₀ ℕ) :
    wt (fun _ ↦ s) (Finsupp.cons j ν) = s ^ j * wt (fun _ ↦ s) ν := by
  simp [wt, Fin.prod_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ]

theorem mon_cons (j : ℕ) (ν : Fin n →₀ ℕ) (z : Fin (n + 1) → ℂ) :
    mon (Finsupp.cons j ν) z = z 0 ^ j * mon ν (Fin.tail z) := by
  simp [mon, Fin.prod_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ, Fin.tail]

theorem wnorm_slice_ne_top {s : ℝ≥0} (hs : 0 < s) (j : ℕ) {r : MvPowerSeries (Fin (n + 1)) ℂ}
    (hr : wnorm (fun _ ↦ s) r ≠ ∞) : wnorm (fun _ ↦ s) (slice j r) ≠ ∞ := by
  refine ne_top_of_mul_ne_top_of_ne_zero (t := (s : ℝ≥0∞) ^ j) (ne_top_of_le_ne_top hr ?_)
    (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  rw [wnorm, ← ENNReal.tsum_mul_right]
  refine le_trans (le_of_eq (tsum_congr fun ν ↦ ?_))
    (tsum_comp_le_tsum_of_injective (Finsupp.cons_right_injective (y := j))
      (fun μ ↦ ‖MvPowerSeries.coeff μ r‖ₑ * (wt (fun _ ↦ s) μ : ℝ≥0∞)))
  rw [wt_const_cons, ENNReal.coe_mul, ENNReal.coe_pow]
  simp only [slice, MvPowerSeries.coeff_apply]
  ring

/-- `ν ↦ (ν 0, tail ν)`. -/
noncomputable def consEquiv' : ℕ × (Fin n →₀ ℕ) ≃ (Fin (n + 1) →₀ ℕ) where
  toFun p := Finsupp.cons p.1 p.2
  invFun ν := (ν 0, Finsupp.tail ν)
  left_inv p := by simp [Finsupp.cons_zero, Finsupp.tail_cons]
  right_inv ν := Finsupp.cons_tail ν

/-- A series of `t`-degree `< d` evaluates as `∑_{j<d} (j-th slice)(z') t^j`. -/
theorem ev_slices {σ : ℝ≥0} {d : ℕ} {r : MvPowerSeries (Fin (n + 1)) ℂ}
    (hr : wnorm (fun _ ↦ σ) r ≠ ∞) (hrd : ∀ ν : Fin (n + 1) →₀ ℕ, d ≤ ν 0 →
      MvPowerSeries.coeff ν r = 0) {z : Fin (n + 1) → ℂ} (hz : ∀ i, ‖z i‖₊ ≤ σ) :
    ev r z = ∑ j : Fin d, ev (slice j r) (Fin.tail z) * z 0 ^ (j : ℕ) := by
  have hsum := summable_term hr hz
  have hsum' := (consEquiv' (n := n)).summable_iff.2 hsum
  rw [ev, ← (consEquiv' (n := n)).tsum_eq, Summable.tsum_prod (f := fun c ↦
    MvPowerSeries.coeff (consEquiv' c) r * mon (consEquiv' c) z) hsum',
    tsum_eq_sum (s := range d) (fun j hj ↦ ?_)]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [ev, ← _root_.tsum_mul_right]
    refine tsum_congr fun ν ↦ ?_
    simp only [consEquiv', Equiv.coe_fn_mk, mon_cons]
    rw [show MvPowerSeries.coeff ν (slice (j : ℕ) r) =
      MvPowerSeries.coeff (Finsupp.cons (j : ℕ) ν) r from rfl]
    ring
  · rw [mem_range, not_lt] at hj
    have hz0 : ∀ ν : Fin n →₀ ℕ, MvPowerSeries.coeff (Finsupp.cons j ν) r = 0 := fun ν ↦
      hrd _ (by simpa [Finsupp.cons_zero] using hj)
    simp [consEquiv', hz0]

/-- The part of a series involving only `t`. -/
noncomputable def purePart (a : MvPowerSeries (Fin (n + 1)) ℂ) : MvPowerSeries (Fin (n + 1)) ℂ :=
  fun ν ↦ if ∀ i : Fin n, ν i.succ = 0 then MvPowerSeries.coeff ν a else 0

theorem mon_single_zero (ν : Fin (n + 1) →₀ ℕ) (t : ℂ) :
    mon ν (Pi.single 0 t) = if ∀ i : Fin n, ν i.succ = 0 then t ^ ν 0 else 0 := by
  rw [mon, Fin.prod_univ_succ]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]),
      mul_zero]

theorem ev_purePart (a : MvPowerSeries (Fin (n + 1)) ℂ) (z : Fin (n + 1) → ℂ) :
    ev (purePart a) z = ev a (Pi.single 0 (z 0)) := by
  unfold ev
  refine tsum_congr fun ν ↦ ?_
  rw [mon_single_zero]
  simp only [purePart, MvPowerSeries.coeff_apply]
  split_ifs with h
  · rw [mon, Fin.prod_univ_succ]
    simp [h]
  · simp

theorem wnorm_purePart_le (ρ : Fin (n + 1) → ℝ≥0) (a : MvPowerSeries (Fin (n + 1)) ℂ) :
    wnorm ρ (purePart a) ≤ wnorm ρ a := by
  refine tsum_le_tsum fun ν ↦ mul_le_mul_left ?_ _
  simp only [purePart, MvPowerSeries.coeff_apply]
  split_ifs <;> simp

/-- A series with no pure-`t` terms is small at polyradius `(τ, cτ, …, cτ)`. -/
theorem wnorm_cons_le (τ c : ℝ≥0) (hc : c ≤ 1) (h : MvPowerSeries (Fin (n + 1)) ℂ)
    (hpure : ∀ ν : Fin (n + 1) →₀ ℕ, (∀ i : Fin n, ν i.succ = 0) → MvPowerSeries.coeff ν h = 0) :
    wnorm (Fin.cons τ (fun _ ↦ c * τ)) h ≤ c * wnorm (fun _ ↦ τ) h := by
  rw [wnorm, wnorm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ν ↦ ?_
  by_cases hν : ∀ i : Fin n, ν i.succ = 0
  · simp [hpure ν hν]
  · push Not at hν
    obtain ⟨i, hi⟩ := hν
    set m := ∑ i : Fin n, ν i.succ
    have hm : m ≠ 0 := fun h0 ↦ hi (Finset.sum_eq_zero_iff.1 h0 i (mem_univ i))
    have hwt : wt (Fin.cons τ (fun _ ↦ c * τ)) ν = c ^ m * wt (fun _ ↦ τ) ν := by
      simp only [wt, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_pow,
        Finset.prod_mul_distrib, prod_pow_eq_pow_sum, m]
      rw [Fin.sum_univ_succ (f := fun i ↦ ν i), pow_add]
      ring
    rw [hwt, ENNReal.coe_mul, ENNReal.coe_pow]
    calc ‖MvPowerSeries.coeff ν h‖ₑ * ((c : ℝ≥0∞) ^ m * (wt (fun _ ↦ τ) ν : ℝ≥0∞))
        ≤ ‖MvPowerSeries.coeff ν h‖ₑ * ((c : ℝ≥0∞) * (wt (fun _ ↦ τ) ν : ℝ≥0∞)) := by
          gcongr
          exact_mod_cast pow_le_of_le_one zero_le hc hm
      _ = _ := by ring

variable (n) in
theorem tendsto_single_zero :
    Tendsto (fun z : Fin (n + 1) → ℂ ↦ (Pi.single 0 (z 0) : Fin (n + 1) → ℂ)) (𝓝 0) (𝓝 0) := by
  have : Continuous (fun z : Fin (n + 1) → ℂ ↦ (Pi.single 0 (z 0) : Fin (n + 1) → ℂ)) :=
    continuous_single 0 |>.comp (continuous_apply 0)
  simpa using this.tendsto 0

/-- **Weierstrass division by a function with `F(t, 0) = t^d`.** -/
theorem exists_division_of_eq_pow {d : ℕ} {F : (Fin (n + 1) → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (hFd : ∀ᶠ t in 𝓝 (0 : ℂ), F (Pi.single 0 t) = t ^ d) {G : (Fin (n + 1) → ℂ) → ℂ}
    (hG : AnalyticAt ℂ G 0) :
    ∃ Q : (Fin (n + 1) → ℂ) → ℂ, AnalyticAt ℂ Q 0 ∧
      ∃ R : Fin d → (Fin n → ℂ) → ℂ, (∀ j, AnalyticAt ℂ (R j) 0) ∧
        ∀ᶠ z in 𝓝 0, G z = Q z * F z + ∑ j, R j (Fin.tail z) * z 0 ^ (j : ℕ) := by
  classical
  obtain ⟨a, s1, hs1, ha1, hFa⟩ := exists_series_of_analyticAt hF
  obtain ⟨b, s2, hs2, hb2, hGb⟩ := exists_series_of_analyticAt hG
  set τ := min s1 s2
  have hτ : 0 < τ := lt_min hs1 hs2
  have ha : wnorm (fun _ ↦ τ) a ≠ ∞ :=
    ne_top_of_le_ne_top ha1 (wnorm_mono (fun _ ↦ min_le_left _ _) a)
  have hb : wnorm (fun _ ↦ τ) b ≠ ∞ :=
    ne_top_of_le_ne_top hb2 (wnorm_mono (fun _ ↦ min_le_right _ _) b)
  set X : MvPowerSeries (Fin (n + 1)) ℂ := MvPowerSeries.monomial (Finsupp.single 0 d) 1
  set h := purePart a - a
  set a' := a - purePart a + X
  have hah : a' + h = X := by ring
  have hpure : ∀ ν : Fin (n + 1) →₀ ℕ, (∀ i : Fin n, ν i.succ = 0) →
      MvPowerSeries.coeff ν h = 0 := by
    intro ν hν
    rw [map_sub]
    simp only [purePart, MvPowerSeries.coeff_apply]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hν), sub_self]
  have hpa : ∀ ρ, wnorm ρ a ≠ ∞ → wnorm ρ (purePart a) ≠ ∞ := fun ρ h ↦
    ne_top_of_le_ne_top h (wnorm_purePart_le ρ a)
  have hC : wnorm (fun _ ↦ τ) h ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hpa _ ha, ha⟩) (wnorm_sub_le _ _ _)
  set C : ℝ≥0 := (wnorm (fun _ ↦ τ) h).toNNReal
  set c : ℝ≥0 := min 1 (τ ^ d / (2 * (C + 1)))
  have hc0 : 0 < c := lt_min one_pos (div_pos (pow_pos hτ _) (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  set σ := c * τ
  have hσ : 0 < σ := mul_pos hc0 hτ
  have hστ : σ ≤ τ := mul_le_of_le_one_left zero_le hc1
  set ρ : Fin (n + 1) → ℝ≥0 := Fin.cons τ (fun _ ↦ σ)
  have hρ : ∀ i, 0 < ρ i := Fin.cases (by simp [ρ, hτ]) (fun i ↦ by simp [ρ, hσ])
  have hρτ : ∀ i, ρ i ≤ τ := Fin.cases (by simp [ρ]) (fun i ↦ by simpa [ρ] using hστ)
  have hσρ : ∀ i, σ ≤ ρ i := Fin.cases (by simpa [ρ] using hστ) (fun i ↦ by simp [ρ])
  have hcC : c * C ≤ τ ^ d * 2⁻¹ := by
    calc c * C ≤ (τ ^ d / (2 * (C + 1))) * (C + 1) :=
          mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le) zero_le zero_le
      _ = τ ^ d * 2⁻¹ := by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : (C + 1) ≠ 0), div_eq_mul_inv]
  have hh : wnorm ρ h ≤ (ρ 0 : ℝ≥0∞) ^ d * 2⁻¹ := by
    calc wnorm ρ h ≤ c * wnorm (fun _ ↦ τ) h := wnorm_cons_le τ c hc1 h hpure
      _ = ((c * C : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hC]
      _ ≤ ((τ ^ d * 2⁻¹ : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hcC
      _ = (ρ 0 : ℝ≥0∞) ^ d * 2⁻¹ := by
          simp [ρ, ENNReal.coe_inv (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
  have hb' : wnorm ρ b ≠ ∞ := ne_top_of_le_ne_top hb (wnorm_mono hρτ b)
  obtain ⟨q, r, hq, hr, hrd, hbqr⟩ := exists_division_of_small hρ hah hh hb'
  have hqσ : wnorm (fun _ ↦ σ) q ≠ ∞ := ne_top_of_le_ne_top hq (wnorm_mono hσρ q)
  have hrσ : wnorm (fun _ ↦ σ) r ≠ ∞ := ne_top_of_le_ne_top hr (wnorm_mono hσρ r)
  have hXτ : wnorm (fun _ ↦ τ) X ≠ ∞ := by
    rw [wnorm_monomial]; exact ENNReal.coe_ne_top
  have ha'τ : wnorm (fun _ ↦ τ) a' ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((wnorm_add_le _ _ _).trans
      (add_le_add_left (wnorm_sub_le _ _ _) _))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ha, hpa _ ha⟩, hXτ⟩
  have ha'σ : wnorm (fun _ ↦ σ) a' ≠ ∞ :=
    ne_top_of_le_ne_top ha'τ (wnorm_mono (fun _ ↦ hστ) a')
  refine ⟨ev q, analyticAt_ev hσ hqσ, fun j ↦ ev (slice j r),
    fun j ↦ analyticAt_ev hσ (wnorm_slice_ne_top hσ j hrσ), ?_⟩
  have hball : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ i, ‖z i‖₊ ≤ σ := by
    filter_upwards [Metric.eball_mem_nhds (0 : Fin (n + 1) → ℂ)
      (show (0 : ℝ≥0∞) < σ by exact_mod_cast hσ)] with z hz using nnnorm_le_of_mem_eball hz
  have h0 : Tendsto (fun z : Fin (n + 1) → ℂ ↦ z 0) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_apply (0 : Fin (n + 1))).tendsto (0 : Fin (n + 1) → ℂ)
  have hFa' : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), F z = ev a' z := by
    filter_upwards [hFa, (tendsto_single_zero n).eventually hFa, h0.eventually hFd, hball]
      with z hz1 hz2 hz3 hz4
    have hz4τ : ∀ i, ‖z i‖₊ ≤ τ := fun i ↦ (hz4 i).trans hστ
    rw [ev_add (ENNReal.add_ne_top.2 ⟨ha, hpa _ ha⟩ |> ne_top_of_le_ne_top <| wnorm_sub_le _ _ _)
      hXτ hz4τ, ev_sub ha (hpa _ ha) hz4τ, ev_purePart, ev_monomial, mon_single, ← hz2, hz3, hz1]
    ring
  filter_upwards [hGb, hFa', hball] with z hz1 hz2 hz3
  have hqa' : wnorm (fun _ ↦ σ) (q * a') ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hqσ ha'σ) (wnorm_mul_le _ _ _)
  rw [hz1, hbqr, ev_add hqa' hrσ hz3, ev_mul hqσ ha'σ hz3, ← hz2,
    ev_slices hrσ hrd hz3]

/-- **The Weierstrass division theorem** (convergent, at the origin of `ℂ^{n+1}`): if
`t ↦ F(t, 0)` is not identically zero near `0`, there is `d` such that every `G` analytic at `0`
is `Q F + ∑_{j<d} R_j(z') t^j` near `0`, with `Q` and the `R_j` analytic at `0`. -/
theorem exists_division {F : (Fin (n + 1) → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (hreg : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), F (Pi.single 0 t) = 0) :
    ∃ d : ℕ, ∀ G : (Fin (n + 1) → ℂ) → ℂ, AnalyticAt ℂ G 0 →
      ∃ Q : (Fin (n + 1) → ℂ) → ℂ, AnalyticAt ℂ Q 0 ∧
        ∃ R : Fin d → (Fin n → ℂ) → ℂ, (∀ j, AnalyticAt ℂ (R j) 0) ∧
          ∀ᶠ z in 𝓝 0, G z = Q z * F z + ∑ j, R j (Fin.tail z) * z 0 ^ (j : ℕ) := by
  have hsingle : AnalyticAt ℂ (fun t : ℂ ↦ (Pi.single 0 t : Fin (n + 1) → ℂ)) 0 :=
    (ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) ↦ ℂ) 0).analyticAt 0
  have hφ : AnalyticAt ℂ (fun t : ℂ ↦ F (Pi.single 0 t)) 0 := hF.comp_of_eq hsingle (by simp)
  obtain ⟨d, u, hu, hu0, hφu⟩ := (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hφ).2 hreg
  have hproj : AnalyticAt ℂ (fun z : Fin (n + 1) → ℂ ↦ z 0) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) 0).analyticAt 0
  have hU : AnalyticAt ℂ (fun z : Fin (n + 1) → ℂ ↦ u (z 0)) 0 := hu.comp_of_eq hproj rfl
  have hUi : AnalyticAt ℂ (fun z : Fin (n + 1) → ℂ ↦ (u (z 0))⁻¹) 0 := hU.inv hu0
  have hF' : AnalyticAt ℂ (fun z ↦ F z * (u (z 0))⁻¹) 0 := hF.mul hUi
  have hF'd : ∀ᶠ t in 𝓝 (0 : ℂ),
      (fun z : Fin (n + 1) → ℂ ↦ F z * (u (z 0))⁻¹) (Pi.single 0 t) = t ^ d := by
    filter_upwards [hφu, hu.continuousAt.eventually_ne hu0] with t ht hut
    simp only [Pi.single_eq_same, ht, sub_zero, smul_eq_mul]
    field_simp
  refine ⟨d, fun G hG ↦ ?_⟩
  obtain ⟨Q, hQ, R, hR, hGQ⟩ := exists_division_of_eq_pow hF' hF'd hG
  refine ⟨fun z ↦ Q z * (u (z 0))⁻¹, hQ.mul hUi, R, hR, ?_⟩
  filter_upwards [hGQ] with z hz
  rw [hz]
  ring

end R_136

end DartLean
