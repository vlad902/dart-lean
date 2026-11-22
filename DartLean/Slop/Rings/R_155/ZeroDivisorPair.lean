module

public import DartLean.Slop.Rings.R_155.Def
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace DartLean

open Filter Topology
open scoped ContDiff

/-! # `RING_000155` = `C^∞_0(ℝ)`: a pair of zero divisors

DART: *"Let `f(x) = e^{−1/x²}` on `x ≥ 0` and `0` elsewhere, and `g = f(−x)`.  Then `f, g` is a
zero divisor pair."*

Mathlib's `expNegInvGlue` (`x ↦ e^{−1/x}` for `x > 0`, `0` for `x ≤ 0`) is exactly this function
and is already known to be `C^∞` (`expNegInvGlue.contDiff`), so nothing has to be built by hand.
`f · g = 0` **identically**: at each point one of the two factors is on its vanishing side.  And
neither germ is `0` at `0`, because every neighbourhood of `0` contains points where the relevant
factor is strictly positive (`expNegInvGlue.pos_of_pos`). -/

namespace R_155.Domain

/-- `f(x) = e^{−1/x}` for `x > 0`, `0` for `x ≤ 0`. -/
noncomputable def fR : ℝ → ℝ := expNegInvGlue

/-- `g(x) = f(−x)`, the mirror image. -/
noncomputable def gR : ℝ → ℝ := fun x => expNegInvGlue (-x)

theorem fR_smoothNear0 : SmoothNear0 fR := SmoothNear0.of_contDiff (expNegInvGlue.contDiff (n := ⊤))

theorem gR_smoothNear0 : SmoothNear0 gR :=
  SmoothNear0.of_contDiff ((expNegInvGlue.contDiff (n := ⊤)).comp contDiff_neg)

theorem fR_mul_gR : fR * gR = 0 := by
  funext x
  simp only [Pi.mul_apply, Pi.zero_apply, fR, gR]
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h, zero_mul]
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : -x ≤ 0), mul_zero]

/-- The germ of `f` at `0` is nonzero: `f` is positive at every small `x > 0`. -/
theorem gmk_fR_ne_zero : gmk fR fR_smoothNear0 ≠ 0 := by
  intro h
  have hcoe : ((fR : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) := by
    simpa [germSmooth_zero_def] using congrArg (Subtype.val) h
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), fR x = 0 := Germ.coe_eq.mp hcoe
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hx : fR (ε / 2) = 0 := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith)
  exact absurd hx (expNegInvGlue.pos_of_pos (by linarith : (0:ℝ) < ε / 2)).ne'

/-- The germ of `g` at `0` is nonzero: `g` is positive at every small `x < 0`. -/
theorem gmk_gR_ne_zero : gmk gR gR_smoothNear0 ≠ 0 := by
  intro h
  have hcoe : ((gR : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = ↑(0 : ℝ → ℝ) := by
    simpa [germSmooth_zero_def] using congrArg (Subtype.val) h
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), gR x = 0 := Germ.coe_eq.mp hcoe
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hx : gR (-(ε / 2)) = 0 := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith)
  rw [gR, neg_neg] at hx
  exact absurd hx (expNegInvGlue.pos_of_pos (by linarith : (0:ℝ) < ε / 2)).ne'

theorem gmk_mul_eq_zero : gmk fR fR_smoothNear0 * gmk gR gR_smoothNear0 = 0 := by
  refine Subtype.ext ?_
  rw [germSmooth_zero_def]
  change ((fR : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) * ((gR : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ) = _
  rw [← Germ.coe_mul, fR_mul_gR]

end R_155.Domain

end DartLean
