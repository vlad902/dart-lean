module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Rings.R_34.Def
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

namespace DartLean

namespace RR_40

/-- The complex root `w = (1+√-19)/2` of `R_34_poly = X² - X + 5`. -/
noncomputable def w : ℂ := (1 + Complex.I * Real.sqrt 19) / 2

theorem aeval_w : Polynomial.aeval w R_34_poly = 0 := by
  have hw : 2 * w - 1 = Complex.I * Real.sqrt 19 := by rw [w]; ring
  have hsq19 : (Real.sqrt 19 : ℂ) ^ 2 = (19 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 19)]
    norm_num
  have hsq : (2 * w - 1) ^ 2 = -19 := by rw [hw, mul_pow, Complex.I_sq, hsq19]; ring
  unfold R_34_poly
  simp only [map_sub, map_add, Polynomial.aeval_X_pow, Polynomial.aeval_X, map_ofNat]
  linear_combination hsq / 4

/-- `ℤ[X] → ℂ`, sending `X ↦ w`; factors through `R_34 = AdjoinRoot R_34_poly`. -/
noncomputable def emb : R_34 →+* ℂ := AdjoinRoot.lift (algebraMap ℤ ℂ) w aeval_w

@[simp] theorem emb_root : emb (AdjoinRoot.root R_34_poly) = w := AdjoinRoot.lift_root aeval_w

theorem emb_comp_algebraMap : emb.comp (algebraMap ℤ R_34) = algebraMap ℤ ℂ := by
  ext n
  simp [emb]

/-- `emb` is injective: its kernel is an ideal of the domain `R_34` whose contraction to `ℤ`
(along the integral extension `ℤ ⊆ R_34`) is `0` (since `emb` restricted to `ℤ` is the injective
`algebraMap ℤ ℂ`), and a nonzero contraction-`0` ideal cannot exist over an integral extension of
a domain (`IsIntegral.eq_bot_of_under_eq_bot`). -/
theorem emb_injective : Function.Injective emb := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hker : a ∈ RingHom.ker emb := ha
  have hunder : (RingHom.ker emb).under ℤ = ⊥ := by
    rw [eq_bot_iff]
    intro n hn
    rw [Ideal.mem_under, RingHom.mem_ker, ← RingHom.comp_apply, emb_comp_algebraMap] at hn
    have hn0 : n = 0 := Int.cast_injective (α := ℂ) (by simpa using hn)
    simp [hn0]
  have hbot : RingHom.ker emb = ⊥ := Ideal.IsIntegral.eq_bot_of_under_eq_bot ℤ hunder
  rw [hbot] at hker
  exact Ideal.mem_bot.mp hker

end RR_40

/-- `RINGRELATION_000040`: `RING_000034` (ℤ[(1+√-19)/2]) `SUBRING_OF` `RING_000033` (algebraic
integers). `RR_40.emb : R_34 →+* ℂ` (sending the adjoined root to `(1+√-19)/2`) lands in the
algebraic integers since `R_34` is integral over `ℤ` (`map_isIntegral_int`). -/
@[dart_ring_rel]
theorem RR_40 : SubringOf R_34 R_33 :=
  ⟨RingHom.codRestrict RR_40.emb (integralClosure ℤ ℂ)
    (fun a => (mem_integralClosure_iff ℤ ℂ).mpr
      (map_isIntegral_int RR_40.emb (Algebra.IsIntegral.isIntegral a))),
    fun _ _ h => RR_40.emb_injective (congrArg Subtype.val h)⟩

end DartLean
