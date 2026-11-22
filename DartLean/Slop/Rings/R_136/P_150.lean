module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_136.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

open Filter Topology Polynomial
open scoped ContDiff

namespace DartLean

namespace R_136

variable {n : ℕ}

/-- **`O_n` is Henselian** (the analytic implicit function theorem).  Given a monic `f ∈ O_n[Y]`
and `a₀` with `f(a₀) ∈ 𝔪`, `f'(a₀)` a unit, write `f = ∑ Fᵢ(z) Yⁱ` with `Fᵢ` analytic at `0` and
put `Φ(z, y) = ∑ Fᵢ(z) yⁱ`.  Then `Φ(0, a₀(0)) = 0` and `∂_y Φ(0, a₀(0)) ≠ 0`, so the implicit
function theorem for analytic maps (`ContDiffAt.implicitFunction` at smoothness `ω`) gives `ψ`
analytic at `0` with `ψ(0) = a₀(0)` and `Φ(z, ψ(z)) = 0` near `0`; its germ is the required root. -/
instance : HenselianLocalRing (holomorphicGerms n) where
  is_henselian f _ a₀ h₁ h₂ := by
    classical
    set N := f.natDegree
    set c := eval n a₀
    let Φ : (Fin n → ℂ) × ℂ → ℂ := fun p ↦
      ∑ i ∈ Finset.range (N + 1), rep (f.coeff i) p.1 * p.2 ^ i
    -- `f(mk ψ)` is the germ of `z ↦ Φ(z, ψ z)`.
    have hev : ∀ (ψ : (Fin n → ℂ) → ℂ) (hψ : AnalyticAt ℂ ψ 0),
        ∃ h, f.eval (mk ψ hψ) = mk (fun z ↦ Φ (z, ψ z)) h := by
      intro ψ hψ
      refine ⟨Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_rep _).mul (hψ.pow i), ?_⟩
      rw [eval_eq_sum_range]
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [← mk_rep (f.coeff i), mk_pow, mk_mul]]
      rw [sum_mk _ (fun i ↦ rep (f.coeff i) * ψ ^ i)
        (fun i ↦ (analyticAt_rep _).mul (hψ.pow i))]
      rfl
    -- `Φ(0, ·)` is the reduction of `f` at the origin.
    have hq : ∀ y, Φ (0, y) = (f.map (eval n)).eval y := by
      intro y
      rw [eval_eq_sum_range' (n := N + 1)
        (Nat.lt_succ_of_le (natDegree_map_le))]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_map, rep_zero_eq_eval]
    have hΦu : Φ (0, c) = 0 := by
      rw [hq, eval_map, eval₂_at_apply]
      exact mem_maximalIdeal_iff.mp h₁
    set d := (f.map (eval n)).derivative.eval c
    have hd : d ≠ 0 := by
      simp only [d]
      rw [derivative_map, eval_map, eval₂_at_apply]
      exact isUnit_iff.mp h₂
    have hΦan : AnalyticAt ℂ Φ (0, c) :=
      Finset.analyticAt_fun_sum _ fun i _ ↦
        ((analyticAt_rep _).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow i)
    have hcd : ContDiffAt ℂ ω Φ (0, c) := hΦan.contDiffAt
    have hderiv : (fderiv ℂ Φ (0, c)).comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ) =
        ContinuousLinearMap.toSpanSingleton ℂ d := by
      have h1 : HasFDerivAt (fun y : ℂ ↦ Φ (0, y))
          ((fderiv ℂ Φ (0, c)).comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ)) c :=
        hΦan.differentiableAt.hasFDerivAt.comp c (hasFDerivAt_prodMk_right 0 c)
      have h2 : HasFDerivAt (fun y : ℂ ↦ Φ (0, y)) (ContinuousLinearMap.toSpanSingleton ℂ d) c := by
        have := ((f.map (eval n)).hasDerivAt c).hasFDerivAt
        simpa only [← hq] using this
      exact h1.unique h2
    have if₂ : ((fderiv ℂ Φ (0, c)).comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ)).IsInvertible := by
      rw [hderiv]
      refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd), ?_⟩
      ext
      simp
    have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
    set ψ := hcd.implicitFunction pn if₂
    have hψ : AnalyticAt ℂ ψ 0 := (hcd.contDiffAt_implicitFunction pn if₂).analyticAt
    have hψ0 : ψ 0 = c := hcd.implicitFunction_apply_self pn if₂
    have hroot := hcd.eventually_apply_implicitFunction pn if₂
    obtain ⟨h, hfψ⟩ := hev ψ hψ
    refine ⟨mk ψ hψ, ?_, ?_⟩
    · rw [IsRoot, hfψ, mk_eq_zero_iff]
      filter_upwards [hroot] with z hz
      rw [Pi.zero_apply, ← hΦu]
      exact hz
    · rw [mem_maximalIdeal_iff, map_sub, eval_mk, hψ0, sub_self]

end R_136

instance (prm : R_136.Param) : HenselianLocalRing (R_136 prm) :=
  inferInstanceAs (HenselianLocalRing (holomorphicGerms prm.n))

/-- **`PROP_000150` ("Henselian local") holds for `RING_000136`.** -/
@[dart_ring_property]
theorem P_150_R_136 (prm : R_136.Param) : P_150 (R_136 prm) :=
  ⟨CommMagma.to_isCommutative, inferInstance⟩

end DartLean
