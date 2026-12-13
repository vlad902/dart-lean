module

public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.CommutativeAlgebra.IntegralClosureTower
public import DartLean.Slop.Rings.R_127.P_119
public import DartLean.Slop.Rings.R_127.OrderS
import Mathlib.Tactic.ENatToNat
import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127` is not universally Japanese (`PROP_000139`)

`R/WR = S/zS =: D` is a one-dimensional Noetherian local domain (`z` is prime in `S`,
`R_127.N.zS_prime`) and a finite-type `R`-algebra (`W ↦ 0`).  It is not Japanese: with
`u_i = y + ∑_{j≤i} aⱼxʲ` Nagata's relation `x^i z_{i+1} = z − u_i²` reads `u_i² = −x^i z_{i+1}`
in `D`, so the fractions

  `α_n = u_{2n+2} / x^{n+1} ∈ Frac D`

satisfy `α_n² = −z_{2n+3} ∈ D` (integral), `α_n = c_n + x·α_{n+1}` with
`c_n = −(a_{2n+3}x^{n+2} + a_{2n+4}x^{n+3}) ∈ D`, and `α_n ∉ D`: otherwise
`y ∈ (x, z)S`, which fails under `S → k⟦y⟧` (`x ↦ 0`, `y ↦ y`, `z ↦ y²`).
`not_module_finite_integralClosure_of_tower` then shows the normalization of `D` is not finite.
This is the elementwise form of Nagata's "the completion `k[[x,y]]/((y + w)²)` of `S/zS` is not
reduced". -/

namespace R_127

open Polynomial R_127.N

variable (prm : R_127.Param.{u})

instance isPrime_span_zS : (Ideal.span {zS_127 prm}).IsPrime :=
  (Ideal.span_singleton_prime (zS_prime prm).ne_zero).mpr (zS_prime prm)

/-- `D = S/(z)`. -/
abbrev D : Type u := S_127 prm ⧸ Ideal.span {zS_127 prm}

instance : IsNoetherianRing (S_127 prm) := isNoetherianRing_S prm

instance : IsLocalRing (D prm) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- `T → D`. -/
noncomputable def θ : R_127T prm →+* D prm :=
  (Ideal.Quotient.mk _).comp (algebraMap (R_127T prm) (S_127 prm))

theorem ρ_algebraMap (t : R_127T prm) :
    DartLean.R_127.Ord.ρ prm (algebraMap (R_127T prm) (S_127 prm) t) = modX _ (t : R_127.Core.A (R_127k prm)) := by
  simp [DartLean.R_127.Ord.ρ, toA_algebraMap]

theorem ρ_xS : DartLean.R_127.Ord.ρ prm (xS prm) = 0 := by simp [DartLean.R_127.Ord.ρ, toA_xS, modX_xA]

theorem ρ_zS : DartLean.R_127.Ord.ρ prm (zS_127 prm) = PowerSeries.X ^ 2 := by
  have hw : modX _ (R_127.Core.wA prm.w) = 0 := by
    simp [R_127.Core.wA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, prm.constantCoeff_eq]
  simp [DartLean.R_127.Ord.ρ, toA_zS, R_127.Core.zA, hw, R_127.Core.yA]

/-- `u_{2n+2} = y + ∑_{j≤2n+2} aⱼxʲ ∈ T`. -/
noncomputable def uT (n : ℕ) : R_127T prm := R_127.Core.yElt prm.w + R_127.Core.truncT prm (2 * n + 3)

/-- `c_n ∈ T` with `u_{2n+2} − u_{2n+4} = x^{n+1} c_n`. -/
noncomputable def cT (n : ℕ) : R_127T prm :=
  -(algebraMap (R_127k prm) (R_127T prm) (PowerSeries.coeff (2 * n + 3) prm.w)
      * R_127.Core.xElt prm.w ^ (n + 2)
    + algebraMap (R_127k prm) (R_127T prm) (PowerSeries.coeff (2 * n + 4) prm.w)
      * R_127.Core.xElt prm.w ^ (n + 3))

theorem uT_sub_uT (n : ℕ) : uT prm n - uT prm (n + 1) = R_127.Core.xElt prm.w ^ (n + 1) * cT prm n := by
  simp only [uT, cT, R_127.Core.truncT, show 2 * (n + 1) + 3 = 2 * n + 3 + 1 + 1 by ring,
    Finset.sum_range_succ]
  ring

theorem uT_sq (n : ℕ) :
    uT prm n ^ 2 = R_127.Core.zsElt prm.w 0 - R_127.Core.xElt prm.w ^ (2 * n + 2) * R_127.Core.zsElt prm.w (2 * n + 2) := by
  have h := R_127.Core.zsElt_zero_sub_sq prm (2 * n + 1)
  rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring, show 2 * n + 1 + 1 = 2 * n + 2 by ring] at h
  rw [uT, ← h]
  ring

theorem θ_zsElt_zero : θ prm (R_127.Core.zsElt prm.w 0) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem θ_uT_sq (n : ℕ) :
    θ prm (uT prm n) ^ 2
      = -(θ prm (R_127.Core.xElt prm.w) ^ (n + 1)) ^ 2 * θ prm (R_127.Core.zsElt prm.w (2 * n + 2)) := by
  rw [← map_pow, uT_sq, map_sub, θ_zsElt_zero, map_mul, map_pow]
  ring

theorem ρ_truncT (n : ℕ) :
    DartLean.R_127.Ord.ρ prm (algebraMap (R_127T prm) (S_127 prm) (R_127.Core.truncT prm n)) = 0 := by
  have hx : DartLean.R_127.Ord.ρ prm (algebraMap (R_127T prm) (S_127 prm) (R_127.Core.xElt prm.w)) = 0 := ρ_xS prm
  simp only [R_127.Core.truncT, map_sum, map_mul, map_pow, hx]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases j with _ | j
  · have h0 : PowerSeries.coeff 0 prm.w = 0 := prm.constantCoeff_eq
    simp [h0]
  · simp

/-- **`y ∉ (x, z)S`.** -/
theorem uT_not_mem (n : ℕ) (a b : S_127 prm) :
    algebraMap (R_127T prm) (S_127 prm) (uT prm n) ≠ xS prm * a + zS_127 prm * b := by
  intro h
  have h' := congrArg (DartLean.R_127.Ord.ρ prm) h
  have hy : DartLean.R_127.Ord.ρ prm (algebraMap (R_127T prm) (S_127 prm) (R_127.Core.yElt prm.w)) = PowerSeries.X := by
    rw [ρ_algebraMap]; simp [R_127.Core.yElt, R_127.Core.yA]
  rw [uT, map_add, map_add, hy, ρ_truncT, map_add, map_mul, map_mul, ρ_xS, ρ_zS] at h'
  have h1 : (PowerSeries.X : PowerSeries (R_127k prm)) * (1 - PowerSeries.X * DartLean.R_127.Ord.ρ prm b) = 0 := by
    linear_combination h'
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact PowerSeries.X_ne_zero h2
  · have := congrArg PowerSeries.constantCoeff h2
    simp at this

theorem xS_not_mem_span : xS prm ∉ Ideal.span {zS_127 prm} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨s, hs⟩
  rcases (xS_prime prm).2.2 _ _ (hs ▸ dvd_refl _ : xS prm ∣ zS_127 prm * s) with h | ⟨t, rfl⟩
  · exact not_xS_dvd_zS prm h
  · have hx0 := xS_ne_zero prm
    have h1 : zS_127 prm * t = 1 := by
      have : xS prm * (zS_127 prm * t) = xS prm * 1 := by linear_combination (-1 : S_127 prm) * hs
      exact mul_left_cancel₀ hx0 this
    exact (IsLocalRing.mem_maximalIdeal _).mp (zS_127_mem_maximalIdeal prm)
      (isUnit_iff_exists_inv.mpr ⟨t, h1⟩)

theorem θ_x_ne_zero : θ prm (R_127.Core.xElt prm.w) ≠ 0 := by
  intro h
  exact xS_not_mem_span prm (Ideal.Quotient.eq_zero_iff_mem.mp h)

theorem θ_x_mem : θ prm (R_127.Core.xElt prm.w) ∈ IsLocalRing.maximalIdeal (D prm) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : D prm)
  have h1 : Ideal.Quotient.mk (Ideal.span {zS_127 prm}) (xS prm * s - 1) = 0 := by
    rw [map_sub, map_mul, hs, map_one]
    change θ prm (R_127.Core.xElt prm.w) * _ - 1 = 0
    rw [← hu, Units.mul_inv, sub_self]
  have h2 := Ideal.Quotient.eq_zero_iff_mem.mp h1
  have h3 : xS prm * s - 1 ∈ IsLocalRing.maximalIdeal (S_127 prm) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (zS_127_mem_maximalIdeal prm) h2
  have h4 : xS prm * s ∈ IsLocalRing.maximalIdeal (S_127 prm) :=
    Ideal.mul_mem_right _ _ (xS_mem_maximalIdeal prm)
  have h5 : (1 : S_127 prm) ∈ IsLocalRing.maximalIdeal (S_127 prm) := by
    simpa using Ideal.sub_mem _ h4 h3
  exact (IsLocalRing.maximalIdeal.isMaximal (S_127 prm)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h5)

local notation "L" => FractionRing (D prm)

/-- `α_n = u_{2n+2}/x^{n+1} ∈ Frac D`. -/
noncomputable def α (n : ℕ) : L :=
  algebraMap (D prm) L (θ prm (uT prm n)) / algebraMap (D prm) L (θ prm (R_127.Core.xElt prm.w)) ^ (n + 1)

theorem xL_ne_zero : algebraMap (D prm) L (θ prm (R_127.Core.xElt prm.w)) ≠ 0 :=
  (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (θ_x_ne_zero prm)))

theorem α_sq (n : ℕ) : α prm n ^ 2 = algebraMap (D prm) L (-θ prm (R_127.Core.zsElt prm.w (2 * n + 2))) := by
  have hx := xL_ne_zero prm
  have h := congrArg (algebraMap (D prm) L) (θ_uT_sq prm n)
  simp only [map_pow, map_mul, map_neg] at h
  rw [α, div_pow, h, map_neg]
  field_simp

theorem α_isIntegral (n : ℕ) : IsIntegral (D prm) (α prm n) := by
  refine IsIntegral.of_pow (n := 2) two_pos ?_
  rw [α_sq]
  exact isIntegral_algebraMap

theorem α_step (n : ℕ) :
    α prm n = algebraMap (D prm) L (θ prm (cT prm n))
      + algebraMap (D prm) L (θ prm (R_127.Core.xElt prm.w)) * α prm (n + 1) := by
  have hx := xL_ne_zero prm
  have h := congrArg (fun t => algebraMap (D prm) L (θ prm t)) (uT_sub_uT prm n)
  simp only [map_sub, map_mul, map_pow] at h
  simp only [α]
  have e1 : algebraMap (D prm) L (θ prm (R_127.Core.xElt prm.w))
      * (algebraMap (D prm) L (θ prm (uT prm (n + 1)))
        / algebraMap (D prm) L (θ prm (R_127.Core.xElt prm.w)) ^ (n + 1 + 1))
      = algebraMap (D prm) L (θ prm (uT prm (n + 1)))
        / algebraMap (D prm) L (θ prm (R_127.Core.xElt prm.w)) ^ (n + 1) := by
    rw [pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ hx]
  rw [e1, eq_comm, ← eq_sub_iff_add_eq, ← sub_div, eq_div_iff (pow_ne_zero _ hx), h]
  ring

theorem α_not_mem (n : ℕ) : α prm n ∉ Set.range (algebraMap (D prm) L) := by
  rintro ⟨d, hd⟩
  have hx := xL_ne_zero prm
  have h1 : algebraMap (D prm) L (θ prm (uT prm n))
      = algebraMap (D prm) L (d * θ prm (R_127.Core.xElt prm.w) ^ (n + 1)) := by
    rw [map_mul, hd, α, map_pow]
    field_simp
  have h2 := IsFractionRing.injective (D prm) L h1
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
  have h3 : algebraMap (R_127T prm) (S_127 prm) (uT prm n) - s * xS prm ^ (n + 1)
      ∈ Ideal.span {zS_127 prm} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow]
    change θ prm (uT prm n) - _ * θ prm (R_127.Core.xElt prm.w) ^ (n + 1) = 0
    rw [h2, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h3
  refine uT_not_mem prm n (s * xS prm ^ n) b ?_
  rw [← hb]
  ring

/-- **`D = S/zS` is not Japanese**: its normalization is not a finite `D`-module. -/
theorem not_module_finite_integralClosure :
    ¬ Module.Finite (D prm) (integralClosure (D prm) L) :=
  not_module_finite_integralClosure_of_tower (θ prm (R_127.Core.xElt prm.w)) (θ_x_mem prm) (α prm)
    (fun n => θ prm (cT prm n)) (α_isIntegral prm) (α_step prm) (α_not_mem prm)

/-- `R → D`, `W ↦ 0`. -/
noncomputable def toD : R_127 prm →+* D prm :=
  Ideal.Quotient.lift (Ideal.span {f_127 prm}) (eval₂RingHom (Ideal.Quotient.mk _) 0)
    fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul]
      refine mul_eq_zero_of_right _ ?_
      simp only [f_127, coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_C]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      ring

theorem toD_surjective : Function.Surjective (toD prm) := by
  intro d
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
  exact ⟨Ideal.Quotient.mk _ (C s), by rw [toD, Ideal.Quotient.lift_mk]; simp⟩

end R_127

/-- **`RING_000127` lacks `PROP_000139`** (universally Japanese): `R/WR = S/zS` is a finite-type
`R`-algebra and a domain, but not Japanese (Nagata, *Local Rings*, App. Ex. 7). -/
@[dart_ring_property]
theorem not_P_139_R_127 (prm : R_127.Param.{u}) : ¬ P_139 (R_127 prm) := by
  rintro ⟨_, hJ⟩
  let : Algebra (R_127 prm) (R_127.D prm) := (R_127.toD prm).toAlgebra
  have hft : Algebra.FiniteType (R_127 prm) (R_127.D prm) :=
    RingHom.FiniteType.of_surjective _ (R_127.toD_surjective prm)
  exact R_127.not_module_finite_integralClosure prm
    (hJ (R_127.D prm) hft inferInstance (FractionRing (R_127.D prm)) inferInstance)

end DartLean
