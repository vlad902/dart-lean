module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.RingTheory.PowerSeries.Basic
public import DartLean.Slop.Rings.R_155.Def
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section

namespace DartLean

open Filter Topology
open scoped ContDiff

/-! # The Taylor-series map of `RING_000155`

`taylor : R_155 →+* ℝ⟦X⟧` sends the germ of `f` to `∑ f⁽ⁿ⁾(0)/n! Xⁿ`.  It is well defined on
germs (`Filter.EventuallyEq.iteratedDeriv_eq`), multiplicative by the Leibniz rule
(`iteratedDeriv_mul`), sends `germX` to `X`, and its constant coefficient is evaluation at `0`. -/

namespace R_155

/-- The underlying germ of an element of `R_155`. -/
noncomputable abbrev gv (x : R_155) : Germ (𝓝 (0 : ℝ)) ℝ := Subtype.val (show ↥germSmooth from x)

theorem gv_mul (x y : R_155) : gv (x * y) = gv x * gv y := rfl
theorem gv_add (x y : R_155) : gv (x + y) = gv x + gv y := rfl
theorem gv_one : gv 1 = ↑(1 : ℝ → ℝ) := rfl
theorem gv_zero : gv 0 = ↑(0 : ℝ → ℝ) := rfl

/-- A chosen representative of a germ. -/
noncomputable def rep (x : R_155) : ℝ → ℝ := (germSmooth_exists_rep x).choose

theorem rep_smooth (x : R_155) : SmoothNear0 (rep x) :=
  (germSmooth_exists_rep x).choose_spec.1

theorem rep_contDiffAt (x : R_155) : ContDiffAt ℝ ∞ (rep x) 0 :=
  (rep_smooth x).contDiffAt

theorem coe_rep (x : R_155) : gv x = ↑(rep x) :=
  (germSmooth_exists_rep x).choose_spec.2

/-- The `n`-th Taylor coefficient at `0`. -/
noncomputable def tc (n : ℕ) (f : ℝ → ℝ) : ℝ := iteratedDeriv n f 0 / n.factorial

theorem tc_rep {x : R_155} {f : ℝ → ℝ} (hx : gv x = ↑f)
    (n : ℕ) : tc n (rep x) = tc n f := by
  have h : rep x =ᶠ[𝓝 0] f := Germ.coe_eq.mp ((coe_rep x).symm.trans hx)
  simp only [tc, h.iteratedDeriv_eq n]

/-- The Taylor map as a function. -/
noncomputable def taylorFun (x : R_155) : PowerSeries ℝ := PowerSeries.mk fun n => tc n (rep x)

theorem coeff_taylorFun {x : R_155} {f : ℝ → ℝ}
    (hx : gv x = ↑f) (n : ℕ) :
    PowerSeries.coeff n (taylorFun x) = tc n f := by
  rw [taylorFun, PowerSeries.coeff_mk, tc_rep hx]

theorem tc_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (n : ℕ) :
    tc n (f * g) = ∑ p ∈ Finset.antidiagonal n, tc p.1 f * tc p.2 g := by
  rw [tc, iteratedDeriv_mul (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac := Nat.choose_mul_factorial_mul_factorial hi
  have h1 : (n.factorial : ℝ) = n.choose i * i.factorial * (n - i).factorial := by
    exact_mod_cast hfac.symm
  simp only [tc]
  rw [h1]
  have := Nat.factorial_pos i
  have := Nat.factorial_pos (n - i)
  have hc : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
  field_simp

theorem tc_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (n : ℕ) :
    tc n (f + g) = tc n f + tc n g := by
  rw [tc, iteratedDeriv_add (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)), add_div]
  rfl

theorem tc_const (c : ℝ) (n : ℕ) : tc n (fun _ => c) = if n = 0 then c else 0 := by
  rw [tc, iteratedDeriv_const]
  split_ifs with h <;> simp [h]

/-- **The Taylor map** `R_155 →+* ℝ⟦X⟧`. -/
noncomputable def taylor : R_155 →+* PowerSeries ℝ where
  toFun := taylorFun
  map_one' := by
    ext n
    rw [coeff_taylorFun (f := fun _ => (1 : ℝ)) gv_one, tc_const, PowerSeries.coeff_one]
  map_zero' := by
    ext n
    rw [coeff_taylorFun (f := fun _ => (0 : ℝ)) gv_zero, tc_const, map_zero]
    simp
  map_mul' x y := by
    ext n
    have hxy : gv (x * y) = ↑(rep x * rep y) := by
      rw [Germ.coe_mul, ← coe_rep, ← coe_rep]; rfl
    rw [coeff_taylorFun hxy, tc_mul (rep_contDiffAt x) (rep_contDiffAt y), PowerSeries.coeff_mul]
    simp only [taylorFun, PowerSeries.coeff_mk]
  map_add' x y := by
    ext n
    have hxy : gv (x + y) = ↑(rep x + rep y) := by
      rw [Germ.coe_add, ← coe_rep, ← coe_rep]; rfl
    rw [coeff_taylorFun hxy, tc_add (rep_contDiffAt x) (rep_contDiffAt y), map_add]
    simp only [taylorFun, PowerSeries.coeff_mk]

theorem coeff_taylor {x : R_155} {f : ℝ → ℝ}
    (hx : gv x = ↑f) (n : ℕ) :
    PowerSeries.coeff n (taylor x) = tc n f :=
  coeff_taylorFun hx n

theorem constantCoeff_taylor {x : R_155} {f : ℝ → ℝ}
    (hx : gv x = ↑f) :
    PowerSeries.constantCoeff (taylor x) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor hx]
  simp [tc]

theorem taylor_germX : taylor (germX : R_155) = PowerSeries.X := by
  ext n
  rw [coeff_taylor (f := id) rfl, PowerSeries.coeff_X, tc, iteratedDeriv_id]
  rcases n with _ | _ | n <;> simp

end R_155

end DartLean
