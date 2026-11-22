module

public import DartLean.Slop.Rings.R_37.MittagLeffler
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace DartLean

open Filter Topology

namespace R_37

/-! # Units of the ring of entire functions lift modulo any element

The main result, `DartLean.R_37.exists_add_mul_ne_zero`, is the analytic heart of *stable range
one* for the ring `R` of entire functions: if `b ≠ 0` and `a` has no zero in common with `b`,
then `a + y * b` is **nowhere vanishing** — i.e. a unit of `R` — for a suitable entire `y`.

Since `a + y * b` runs exactly over the coset `a + (b)`, this says that the map `R^× → (R/(b))^×`
is surjective, which for a commutative ring is precisely stable range one.

The proof is the classical one.  A unit of `R` is exactly an entire `exp ∘ T` (`ℂ` is simply
connected), so one has to produce an entire `T` with `exp ∘ T ≡ a (mod b)`.  Near each zero `ζ`
of `b` the function `a` is nonvanishing and therefore has an analytic logarithm `L ζ`
(`exists_analytic_log`); the Mittag-Leffler interpolation theorem
`DartLean.R_37.exists_entire_interp` produces a *single* entire `T` agreeing with every `L ζ`
to the order of `b` at `ζ`, and then `exp ∘ T - a` is divisible by `b` because
`exp u - 1` vanishes at least to the order of `u`.
-/

/-- **Local logarithm.**  An entire function that does not vanish at `ζ` has an analytic
logarithm on a neighbourhood of `ζ`. -/
theorem exists_analytic_log {a : ℂ → ℂ} (ha : Differentiable ℂ a) {ζ : ℂ} (hζ : a ζ ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L ζ ∧ ∀ᶠ z in 𝓝 ζ, Complex.exp (L z) = a z := by
  refine ⟨fun z => Complex.log (a ζ) + Complex.log (a z / a ζ), ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun z => a z / a ζ) ζ :=
      (ha.analyticAt ζ).div analyticAt_const hζ
    have h2 : a ζ / a ζ ∈ Complex.slitPlane := by
      rw [div_self hζ]
      simp [Complex.mem_slitPlane_iff]
    exact analyticAt_const.add (h1.clog h2)
  · have hne : ∀ᶠ z in 𝓝 ζ, a z ≠ 0 := ha.continuous.continuousAt.eventually_ne hζ
    filter_upwards [hne] with z hz
    rw [Complex.exp_add, Complex.exp_log hζ, Complex.exp_log (div_ne_zero hz hζ)]
    field_simp

/-- `Complex.exp w - 1 = w * H w` near `0`, for an analytic `H`: the exponential minus one
vanishes at least to the order of its argument. -/
theorem exists_expm1_factor :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), Complex.exp w - 1 = w * H w := by
  have hA : AnalyticAt ℂ (fun w : ℂ => Complex.exp w - 1) 0 :=
    (Complex.differentiable_exp.sub (differentiable_const 1)).analyticAt 0
  have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w : ℂ => Complex.exp w - 1) 0 := by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero]
    exact analyticOrderAt_ne_zero.mpr ⟨hA, by simp⟩
  obtain ⟨H, hH, hHe⟩ := (natCast_le_analyticOrderAt hA).mp h1
  refine ⟨H, hH, ?_⟩
  filter_upwards [hHe] with w hw
  simpa [smul_eq_mul] using hw

/-- **Unit lifting in the ring of entire functions.**  If `b` is a nonzero entire function and the
entire function `a` has no zero in common with `b`, then there is an entire `y` for which
`a + y * b` vanishes nowhere, i.e. is a unit of the ring of entire functions.

This is the analytic content of `PROP_000027` (stable range one) for `RING_000037`. -/
theorem exists_add_mul_ne_zero {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hb0 : ∃ z, b z ≠ 0) (hcop : ∀ z, b z = 0 → a z ≠ 0) :
    ∃ y : ℂ → ℂ, Differentiable ℂ y ∧ ∀ z, a z + y z * b z ≠ 0 := by
  classical
  -- Analytic logarithms of `a` at the zeros of `b`.
  have hLex : ∀ ζ : ℂ, ∃ L : ℂ → ℂ, b ζ = 0 →
      AnalyticAt ℂ L ζ ∧ ∀ᶠ z in 𝓝 ζ, Complex.exp (L z) = a z := by
    intro ζ
    by_cases hζ : b ζ = 0
    · obtain ⟨L, h1, h2⟩ := exists_analytic_log ha (hcop ζ hζ)
      exact ⟨L, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hζ⟩
  choose L hL using hLex
  -- One entire `T` interpolating all of them to the order of `b`.
  obtain ⟨T, hTd, hTord⟩ := exists_entire_interp hb hb0 L fun ζ hζ => (hL ζ hζ).1
  obtain ⟨H, hH, hHe⟩ := exists_expm1_factor
  have hEd : Differentiable ℂ fun z => Complex.exp (T z) - a z := hTd.cexp.sub ha
  have hord : ∀ ζ, analyticOrderAt b ζ
      ≤ analyticOrderAt (fun z => Complex.exp (T z) - a z) ζ := by
    intro ζ
    by_cases hζ : b ζ = 0
    · have hkcast : ((analyticOrderNatAt b ζ : ℕ) : ℕ∞) = analyticOrderAt b ζ :=
        natCast_analyticOrderNatAt hb hb0 ζ
      set k : ℕ := analyticOrderNatAt b ζ with hk
      rw [← hkcast]
      have hk0 : k ≠ 0 :=
        Nat.pos_iff_ne_zero.mp ((analyticOrderNatAt_pos_iff hb hb0 ζ).mpr hζ)
      have hsub : AnalyticAt ℂ (fun z => T z - L ζ z) ζ :=
        (hTd.analyticAt ζ).fun_sub (hL ζ hζ).1
      obtain ⟨g, hg, hge⟩ := (natCast_le_analyticOrderAt hsub (n := k)).mp
        (by rw [hkcast]; exact hTord ζ)
      have hu0 : T ζ - L ζ ζ = 0 := by
        have h := hge.self_of_nhds
        simpa [zero_pow hk0] using h
      have hHat : AnalyticAt ℂ H (T ζ - L ζ ζ) := by rw [hu0]; exact hH
      have hHc : AnalyticAt ℂ (fun z => H (T z - L ζ z)) ζ := by
        simpa [Function.comp_def] using
          hHat.comp (f := fun z => T z - L ζ z) (x := ζ) hsub
      have hev : (fun z => Complex.exp (T z) - a z) =ᶠ[𝓝 ζ]
          fun z => (z - ζ) ^ k • (a z * (g z * H (T z - L ζ z))) := by
        have h2 : ∀ᶠ z in 𝓝 ζ,
            Complex.exp (T z - L ζ z) - 1 = (T z - L ζ z) * H (T z - L ζ z) := by
          have htend : Tendsto (fun z => T z - L ζ z) (𝓝 ζ) (𝓝 0) := by
            rw [← hu0]
            exact hsub.continuousAt.tendsto
          exact htend.eventually hHe
        filter_upwards [(hL ζ hζ).2, h2, hge] with z hz1 hz2 hz3
        have hsplit : Complex.exp (T z) = Complex.exp (L ζ z) * Complex.exp (T z - L ζ z) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        have hexp1 : Complex.exp (T z - L ζ z) = 1 + (T z - L ζ z) * H (T z - L ζ z) := by
          linear_combination hz2
        simp only [smul_eq_mul] at hz3 ⊢
        rw [hsplit, hz1, hexp1, hz3]
        ring
      exact (natCast_le_analyticOrderAt (hEd.analyticAt ζ)).mpr
        ⟨fun z => a z * (g z * H (T z - L ζ z)),
          (ha.analyticAt ζ).fun_mul (hg.fun_mul hHc), hev⟩
    · rw [analyticOrderAt_eq_zero.mpr (Or.inr hζ)]
      exact zero_le
  obtain ⟨y, hyd, hye⟩ := exists_mul_of_analyticOrderAt_le hEd hb hb0 hord
  refine ⟨y, hyd, fun z => ?_⟩
  have h := congrFun hye z
  simp only [Pi.mul_apply] at h
  have key : a z + y z * b z = Complex.exp (T z) := by linear_combination -h
  rw [key]
  exact Complex.exp_ne_zero _

end R_37

end DartLean
