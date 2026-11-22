module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_130.Def
public import DartLean.Slop.Rings.R_130.EvalIdeal
public import DartLean.Slop.Dimension.MinimalPrimeChainTop
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_130.ContinuousMapWeakGlobalDim
public import DartLean.Slop.Dimension.PrincipalIdealNotFlat
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace DartLean

-- `f = max(0, 1/2 - x)` and `g = max(0, x - 1/2)` are nonzero (each is positive at one endpoint)
-- but `f * g = 0` everywhere (their "bumps" have disjoint supports), so `C([0,1],ℝ)` has
-- nontrivial zero divisors and isn't a domain.
noncomputable def R_130_f : C(unitInterval, ℝ) := ⟨fun x => max 0 (1/2 - (x:ℝ)), by fun_prop⟩
noncomputable def R_130_g : C(unitInterval, ℝ) := ⟨fun x => max 0 ((x:ℝ) - 1/2), by fun_prop⟩

theorem R_130_f_ne_zero : R_130_f ≠ 0 := by
  intro h
  have := congrFun (congrArg (DFunLike.coe) h) ⟨0, unitInterval.zero_mem⟩
  simp [R_130_f] at this

theorem R_130_g_ne_zero : R_130_g ≠ 0 := by
  intro h
  have := congrFun (congrArg (DFunLike.coe) h) ⟨1, unitInterval.one_mem⟩
  simp [R_130_g] at this
  norm_num at this

theorem R_130_f_mul_g : R_130_f * R_130_g = 0 := by
  ext x
  change max 0 (1/2 - (x:ℝ)) * max 0 ((x:ℝ) - 1/2) = 0
  rcases le_total (x:ℝ) (1/2) with h | h
  · have h2 : (x:ℝ) - 1/2 ≤ 0 := by linarith
    rw [max_eq_left h2, mul_zero]
  · have h2 : (1:ℝ)/2 - (x:ℝ) ≤ 0 := by linarith
    rw [max_eq_left h2, zero_mul]

/-- No continuous `c` on `[0,1]` vanishes on `[0, 1/2)` (where `R_130_f > 0`) and equals `1` on
`(1/2, 1]` (where `R_130_g > 0`): it would be both `0` and `1` at `1/2`. -/
theorem R_130_not_separated (c : C(unitInterval, ℝ)) (hfc : R_130_f * c = 0) (hcg : c * R_130_g = R_130_g) :
    False := by
  let p : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (c.continuous.continuousAt (x := p)) (1/2) (by norm_num)
  set e : ℝ := min δ 1 / 4 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1/4 := by rw [he]; linarith [min_le_right δ 1]
  have heδ : e < δ := by rw [he]; linarith [min_le_left δ 1]
  let t₁ : unitInterval := ⟨1/2 - e, by linarith, by linarith⟩
  let t₂ : unitInterval := ⟨1/2 + e, by linarith, by linarith⟩
  have h₁ : c t₁ = 0 := by
    have := congrArg (fun F : C(unitInterval, ℝ) => F t₁) hfc
    change max 0 (1/2 - (1/2 - e)) * _ = 0 at this
    rw [max_eq_right (by linarith)] at this
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have h₂ : c t₂ = 1 := by
    have := congrArg (fun F : C(unitInterval, ℝ) => F t₂) hcg
    change _ * max 0 ((1/2 + e) - 1/2) = max 0 ((1/2 + e) - 1/2) at this
    rw [max_eq_right (by linarith)] at this
    have h' : c t₂ * e = 1 * e := by simpa using this
    exact mul_right_cancel₀ he0.ne' h'
  have d₁ := hball (x := t₁) (by
    change dist (1/2 - e) (1/2 : ℝ) < δ
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have d₂ := hball (x := t₂) (by
    change dist (1/2 + e) (1/2 : ℝ) < δ
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [h₁, Real.dist_eq] at d₁
  rw [h₂, Real.dist_eq] at d₂
  have := (abs_lt.mp d₁)
  have := (abs_lt.mp d₂)
  linarith

/-- **`DIM_000005` lower bound for `RING_000130`: `w.gl.dim C([0,1]) ≥ 2`.**  With
`f = max(0, 1/2 − x)` and `g = max(0, x − 1/2)`, `f g = 0` but no `c` has `f c = 0`, `c g = g`
(`R_130_not_separated`), so the principal ideal `(g)` is not flat
(`PrincipalNotFlat.two_le_weakGlobalDim`).  This is Neville's `[0,1]` is not an F space
(C. W. Neville, *Flat C(X)-modules and F spaces*, Math. Proc. Cambridge Philos. Soc. 106 (1989)
237–244, Theorem 1-1).  The matching upper bound is `R_130_weakGlobalDim_eq`. -/
theorem two_le_weakGlobalDim_R_130 : 2 ≤ weakGlobalDim R_130 :=
  PrincipalNotFlat.two_le_weakGlobalDim (R := C(unitInterval, ℝ)) R_130_f_mul_g
    R_130_not_separated

/-- **`#R_130 = 𝔠`** (DART `DIM_000003`): `C([0,1])` is determined by its values on a countable
dense set, and contains the constants. -/
@[dart_ring_fact]
theorem R_130_card_eq : Cardinal.mk R_130 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · exact mk_continuousMap_le_continuum (X := unitInterval) (Y := ℝ) (by rw [Cardinal.mk_real])
  · rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (f := fun r : ℝ => (ContinuousMap.const unitInterval r : R_130))
      fun r s h => by simpa using congrArg (fun f : C(unitInterval, ℝ) => f 0) h

/-- **`DIM_000001` for `RING_000130`: classical Krull dimension `∞`.**  Some minimal prime lies
strictly below the point ideal `M_0` (`R_130.exists_minimalPrimes_lt_evalIdeal`), and in `C(X, ℝ)`
no prime covers a minimal prime, so `M_0 ⊋ Q₁ ⊋ Q₂ ⊋ ⋯` (`CXPrime.ringKrullDim_eq_top_of_lt`;
Gillman–Jerison, *Rings of Continuous Functions*, 14.8–14.9). -/
@[dart_ring_fact]
theorem R_130_krullDim_eq : ringClassicalKrullDim R_130 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  obtain ⟨P, hP, hlt⟩ := R_130.exists_minimalPrimes_lt_evalIdeal 0
  exact CXPrime.ringKrullDim_eq_top_of_lt hP inferInstance hlt

section
/-- **`DIM_000005` for `RING_000130`: `w.gl.dim C([0,1]) = 2`.**  The lower bound is
`two_le_weakGlobalDim_R_130`; the upper bound `w.gl.dim C(X, ℝ) ≤ 2` holds for every space `X`
(`R_130.weakGlobalDim_le_two`: syzygy modules of finitely generated ideals are flat, via
a continuous polar decomposition). -/
@[dart_ring_fact]
theorem R_130_weakGlobalDim_eq : weakGlobalDim R_130 = 2 :=
  le_antisymm (R_130.weakGlobalDim_le_two unitInterval) two_le_weakGlobalDim_R_130
end

end DartLean
