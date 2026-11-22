module

public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.Rings.R_127.MapToA
public import DartLean.Slop.Rings.R_127.Properties

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127` is not a GCD domain (`PROP_000123`)

`x` is irreducible in `R` but not prime, which is impossible in a GCD domain.

* **Irreducible.**  If `x = αβ`, map to `A = k⟦x⟧⟦y⟧` along `toAR` (`W ↦ y + w`): `x` is prime in
  `A`, so say `toAR α` is a unit of `A`.  Writing `α = aW + b` (`a, b ∈ S`), the constant term of
  `toAR α` is that of `b`, so `b ∉ 𝔪_S` and `α` is a unit of `R` (`R_127.Core.isUnit_of_isUnit_coeff_zero`).
* **Not prime.**  `(W − y)(W + y) = z − y² = x·(z₂ + 2a₁y + a₁²x)` (Nagata's
  `x z₂ = z − (y + a₁x)²`), while `x ∤ W ± y`: under `W ↦ ∓(y + w)` the image of `W ± y` is
  `∓(2y + w) ≢ 0 mod x` (`char k ≠ 2`, `a₀ = 0`). -/

namespace R_127.GCD

open Polynomial

variable (prm : R_127.Param.{u})

/-- `R → A`, `W ↦ -(y + w)`. -/
noncomputable def toAR' : R_127 prm →+* R_127.Core.A (R_127k prm) :=
  Ideal.Quotient.lift (Ideal.span {f_127 prm})
    (eval₂RingHom (R_127.N.toA prm) (-(R_127.Core.yA _ + R_127.Core.wA prm.w))) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      refine mul_eq_zero_of_right _ ?_
      simp [f_127, R_127.N.toA_zS, R_127.Core.zA]
      ring

/-- `W ∈ R`. -/
noncomputable def WR : R_127 prm := Ideal.Quotient.mk _ X

theorem toAR_WR : R_127.toAR prm (WR prm) = R_127.Core.yA _ + R_127.Core.wA prm.w := by
  rw [R_127.toAR, WR, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_X]

theorem toAR'_WR : toAR' prm (WR prm) = -(R_127.Core.yA _ + R_127.Core.wA prm.w) := by
  rw [toAR', WR, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_X]

theorem toAR'_yR : toAR' prm (R_127.yR prm) = R_127.Core.yA _ := by
  rw [toAR', R_127.yR, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_C, R_127.N.toA_yS]

theorem modX_wA : R_127.N.modX _ (R_127.Core.wA prm.w) = 0 := by
  simp [R_127.Core.wA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, prm.constantCoeff_eq]

theorem two_ne_zero_k : (2 : R_127k prm) ≠ 0 := Ring.two_ne_zero prm.ringChar_ne_two

/-- An element of `S` whose image in `A` has nonzero constant term is a unit. -/
theorem isUnit_of_aug_ne_zero {s : S_127 prm} (hs : R_127.Core.aug _ (R_127.N.toA prm s) ≠ 0) :
    IsUnit s := by
  by_contra hu
  have hm : s ∈ IsLocalRing.maximalIdeal (S_127 prm) := hu
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (I_127 prm) (S_127 prm)] at hm
  have hle : (I_127 prm).map (algebraMap (R_127T prm) (S_127 prm)) ≤
      RingHom.ker ((R_127.Core.aug _).comp (R_127.N.toA prm)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, R_127.N.toA_algebraMap]
    exact (R_127.N.mem_I_iff prm t).mp ht
  exact hs (hle hm)

theorem aug_wA : R_127.Core.aug _ (R_127.Core.wA prm.w) = 0 := by
  simp only [R_127.Core.wA, R_127.Core.aug, RingHom.coe_comp, Function.comp_apply,
    PowerSeries.constantCoeff_C]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, prm.constantCoeff_eq]

theorem isUnit_of_isUnit_toAR {α : R_127 prm} (h : IsUnit (R_127.toAR prm α)) : IsUnit α := by
  obtain ⟨a, b, hab⟩ := R_127.Core.exists_normal_form (zS_127 prm) α
  have hab' : α = Ideal.Quotient.mk (Ideal.span {f_127 prm}) (C a * X + C b) := hab
  have hu := R_127.Core.isUnit_of_isUnit_coeff_zero (zS_127_mem_maximalIdeal prm) (a := a)
    (isUnit_of_aug_ne_zero prm (s := b) ?_)
  · exact hab ▸ hu
  have h' := h.map (R_127.Core.aug (R_127k prm))
  rw [isUnit_iff_ne_zero] at h'
  have he : R_127.toAR prm α =
      R_127.N.toA prm a * (R_127.Core.yA _ + R_127.Core.wA prm.w) + R_127.N.toA prm b := by
    rw [hab', R_127.toAR, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_add, eval₂_mul,
      eval₂_C, eval₂_X, eval₂_C]
  rw [he, map_add, map_mul, map_add, R_127.Core.aug_yA, aug_wA, add_zero, mul_zero, zero_add] at h'
  exact h'

theorem xR_ne_zero : R_127.xR prm ≠ 0 := by
  intro h0
  have := congrArg (R_127.toAR prm) h0
  rw [R_127.toAR_xR, map_zero] at this
  exact R_127.Core.xA_ne_zero this

theorem xR_irreducible : Irreducible (R_127.xR prm) := by
  refine ⟨fun hu => ?_, fun α β hab => ?_⟩
  · have := hu.map (R_127.toAR prm)
    rw [R_127.toAR_xR] at this
    exact R_127.N.xA_prime.not_isUnit this
  · have h := congrArg (R_127.toAR prm) hab
    rw [R_127.toAR_xR, map_mul] at h
    rcases R_127.N.xA_prime.irreducible.isUnit_or_isUnit h with h1 | h1
    · exact Or.inl (isUnit_of_isUnit_toAR prm h1)
    · exact Or.inr (isUnit_of_isUnit_toAR prm h1)

/-- `z − y² = x·g` in `S`. -/
theorem zS_sub_yS_sq : ∃ g : S_127 prm, zS_127 prm - R_127.N.yS prm ^ 2 = R_127.N.xS prm * g := by
  set c : R_127T prm := algebraMap (R_127k prm) (R_127T prm) (PowerSeries.coeff 1 prm.w)
  refine ⟨algebraMap (R_127T prm) (S_127 prm)
    (R_127.Core.zsElt prm.w 1 + (c + c) * R_127.Core.yElt prm.w + c ^ 2 * R_127.Core.xElt prm.w), ?_⟩
  have hT : R_127.Core.zsElt prm.w 0 - R_127.Core.yElt prm.w ^ 2 = R_127.Core.xElt prm.w *
      (R_127.Core.zsElt prm.w 1 + (c + c) * R_127.Core.yElt prm.w + c ^ 2 * R_127.Core.xElt prm.w) := by
    apply Subtype.ext
    have h := R_127.Core.xA_pow_mul_zs prm.w 0
    have htr : R_127.Core.trunc prm.w 2 = algebraMap (R_127k prm) (R_127.Core.A (R_127k prm)) (PowerSeries.coeff 1 prm.w)
        * R_127.Core.xA _ := by
      rw [R_127.Core.trunc_eq_sum]
      simp [Finset.sum_range_succ, prm.constantCoeff_eq]
    change R_127.Core.zs prm.w 0 - R_127.Core.yA _ ^ 2 = R_127.Core.xA _ * (R_127.Core.zs prm.w 1 + (
      algebraMap (R_127k prm) (R_127.Core.A (R_127k prm)) (PowerSeries.coeff 1 prm.w) +
      algebraMap (R_127k prm) (R_127.Core.A (R_127k prm)) (PowerSeries.coeff 1 prm.w)) * R_127.Core.yA _ +
      algebraMap (R_127k prm) (R_127.Core.A (R_127k prm)) (PowerSeries.coeff 1 prm.w) ^ 2 * R_127.Core.xA _)
    rw [htr, pow_one] at h
    rw [show R_127.Core.zs prm.w 0 = R_127.Core.zA prm.w from rfl]
    linear_combination (-1 : R_127.Core.A (R_127k prm)) * h
  have := congrArg (algebraMap (R_127T prm) (S_127 prm)) hT
  rw [map_sub, map_pow, map_mul] at this
  exact this

theorem not_xR_dvd (ε : R_127 prm) (hε : ε = 1 ∨ ε = -1) :
    ¬ R_127.xR prm ∣ WR prm + ε * R_127.yR prm := by
  rintro ⟨γ, hγ⟩
  rcases hε with rfl | rfl
  · have h := congrArg (fun r => R_127.N.modX _ (R_127.toAR prm r)) hγ
    simp only [map_add, map_mul, one_mul, toAR_WR, R_127.toAR_yR, R_127.toAR_xR,
      R_127.N.modX_xA, zero_mul, modX_wA, add_zero] at h
    have := congrArg (PowerSeries.coeff 1) h
    simp only [R_127.Core.yA, PowerSeries.map_X, map_add, PowerSeries.coeff_one_X, map_zero] at this
    exact two_ne_zero_k prm (by linear_combination this)
  · have h := congrArg (fun r => R_127.N.modX _ (toAR' prm r)) hγ
    have hx : toAR' prm (R_127.xR prm) = R_127.Core.xA _ := by
      rw [toAR', R_127.xR, Ideal.Quotient.lift_mk, coe_eval₂RingHom, eval₂_C, R_127.N.toA_xS]
    simp only [map_add, map_mul, map_neg, neg_one_mul, toAR'_WR, toAR'_yR, hx,
      R_127.N.modX_xA, zero_mul, modX_wA, add_zero] at h
    have := congrArg (PowerSeries.coeff 1) h
    simp only [R_127.Core.yA, PowerSeries.map_X, map_add, map_neg, PowerSeries.coeff_one_X,
      map_zero] at this
    exact two_ne_zero_k prm (by linear_combination -this)

theorem xR_not_prime : ¬ Prime (R_127.xR prm) := by
  intro hp
  obtain ⟨g, hg⟩ := zS_sub_yS_sq prm
  have hdvd : R_127.xR prm ∣ (WR prm + 1 * R_127.yR prm) * (WR prm + -1 * R_127.yR prm) := by
    refine ⟨Ideal.Quotient.mk _ (C g), ?_⟩
    have hW : WR prm ^ 2 = Ideal.Quotient.mk _ (C (zS_127 prm)) := by
      rw [WR, ← map_pow, Ideal.Quotient.eq]
      exact Ideal.subset_span (by simp [f_127])
    have : (WR prm + 1 * R_127.yR prm) * (WR prm + -1 * R_127.yR prm) =
        WR prm ^ 2 - R_127.yR prm ^ 2 := by ring
    rw [this, hW, R_127.yR, R_127.xR, ← map_pow, ← map_sub, ← map_mul, ← map_pow, ← map_sub,
      ← map_mul, hg]
  rcases hp.dvd_or_dvd hdvd with h | h
  · exact not_xR_dvd prm 1 (Or.inl rfl) h
  · exact not_xR_dvd prm (-1) (Or.inr rfl) h

end R_127.GCD

/-- **`RING_000127` is not a GCD domain** (`PROP_000123`). -/
@[dart_ring_property]
theorem not_P_123_R_127 (prm : R_127.Param.{u}) : ¬ P_123 (R_127 prm) := by
  rintro ⟨_, -, hgcd⟩
  exact R_127.GCD.xR_not_prime prm (R_127.GCD.xR_irreducible prm).prime

end DartLean
