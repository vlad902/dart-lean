module

public import DartLean.Slop.Rings.R_28.Members
public import DartLean.Slop.PI.CyclicAlgebra

@[expose] public section

namespace DartLean

/-! # A field automorphism `σ` of `K`, applied to the coefficients of `K(t)`

* `RatFuncTwist.σR σ : K(t) →+* K(t)`, `p/q ↦ σp/σq`; it has order dividing `3` when `σ` does,
  and commutes with `d/dt` (`R_28.ratRingDerivK K`).
* `RatFuncTwist.norm_ne`: if `u ∈ K` is not a norm `c σc σ²c` from `K`, it is not one from
  `K(t)` either (compare leading coefficients). -/

theorem RingDerivation.map_div_field {L : Type*} [Field L] (d : RingDerivation L) (a b : L) :
    d (a / b) = (b * d a - a * d b) / b ^ 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have h := d.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb] at h
  rw [eq_div_iff (pow_ne_zero 2 hb), h]
  field_simp
  ring

-- Same canonical `ℤ`-algebra structure as in `R_28/Def.lean`.
attribute [local instance 2000] Ring.toIntAlgebra

namespace RatFuncTwist

open _root_.Polynomial

variable {K : Type} [Field K] (σ : K →+* K)

theorem map_nonZeroDivisors_le :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors K[X]).comap (mapRingHom σ) := fun q hq => by
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at *
  exact (Polynomial.map_ne_zero_iff σ.injective).mpr hq

/-- `σ` on the coefficients of `K(t)`. -/
noncomputable def σR : RatFunc K →+* RatFunc K := RatFunc.mapRingHom (mapRingHom σ) (map_nonZeroDivisors_le σ)

theorem σR_div (p q : K[X]) :
    σR σ (algebraMap _ _ p / algebraMap _ _ q)
      = algebraMap _ _ (p.map σ) / algebraMap _ _ (q.map σ) :=
  RatFunc.map_apply_div (mapRingHom σ) (map_nonZeroDivisors_le σ) p q

theorem σR_algebraMap (p : K[X]) :
    σR σ (algebraMap _ (RatFunc K) p) = algebraMap _ _ (p.map σ) := by
  have := σR_div σ p 1
  rwa [map_one, div_one, Polynomial.map_one, map_one, div_one] at this

theorem σR_X : σR σ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, σR_algebraMap, Polynomial.map_X]

theorem σR_C (c : K) : σR σ (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) (σ c) := by
  have hAC : ∀ a : K, algebraMap K (RatFunc K) a = algebraMap K[X] (RatFunc K) (C a) := fun a => by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
  rw [hAC, hAC, σR_algebraMap, Polynomial.map_C]

theorem σR_cube [IsCubeId σ] (r : RatFunc K) : σR σ (σR σ (σR σ r)) = r := by
  have hid : (σ.comp σ).comp σ = RingHom.id K := RingHom.ext fun a => IsCubeId.σ_cube a
  rw [← RatFunc.num_div_denom r, σR_div, σR_div, σR_div, Polynomial.map_map, Polynomial.map_map,
    Polynomial.map_map, Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_id]

instance [IsCubeId σ] : IsCubeId (σR σ) := ⟨σR_cube σ⟩

theorem ratRingDerivK_algebraMap (p : K[X]) :
    R_28.ratRingDerivK K (algebraMap _ (RatFunc K) p) = algebraMap _ _ (derivative p) := by
  rw [R_28.ratRingDerivK, RingDerivation.ofDerivation_apply, derivLocalization_algebraMap]
  rfl

/-- `σR` commutes with `d/dt`. -/
theorem σR_deriv (r : RatFunc K) :
    R_28.ratRingDerivK K (σR σ r) = σR σ (R_28.ratRingDerivK K r) := by
  rw [← RatFunc.num_div_denom r, σR_div, RingDerivation.map_div_field,
    RingDerivation.map_div_field, map_div₀, map_sub, map_mul, map_mul, map_pow]
  simp only [ratRingDerivK_algebraMap, σR_algebraMap, derivative_map]

/-- **Norms from `K(t)`**: if `u` is not a norm from `K`, it is not one from `K(t)`. -/
theorem norm_ne (u : K) (hu : ∀ c : K, c * σ c * σ (σ c) ≠ u) (μ : RatFunc K) :
    μ * σR σ μ * σR σ (σR σ μ) ≠ algebraMap K (RatFunc K) u := by
  intro h
  rw [← RatFunc.num_div_denom μ] at h
  simp only [σR_div] at h
  set p := μ.num
  set q := μ.denom
  have hq : q ≠ 0 := RatFunc.denom_ne_zero μ
  have hA : ∀ f : K[X], f ≠ 0 → algebraMap K[X] (RatFunc K) f ≠ 0 := fun f hf =>
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hf
  have hq1 := hA _ hq
  have hq2 := hA (q.map σ) ((Polynomial.map_ne_zero_iff σ.injective).mpr hq)
  have hq3 := hA ((q.map σ).map σ)
    ((Polynomial.map_ne_zero_iff σ.injective).mpr ((Polynomial.map_ne_zero_iff σ.injective).mpr hq))
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq] at h
  field_simp at h
  simp only [← map_mul] at h
  have hpoly := IsFractionRing.injective K[X] (RatFunc K) h
  have hlc := congrArg leadingCoeff hpoly
  simp only [leadingCoeff_mul, leadingCoeff_map, leadingCoeff_C] at hlc
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  apply hu (p.leadingCoeff / q.leadingCoeff)
  simp only [map_div₀]
  have h1 : σ q.leadingCoeff ≠ 0 := (map_ne_zero σ).mpr hlq
  have h2 : σ (σ q.leadingCoeff) ≠ 0 := (map_ne_zero σ).mpr h1
  field_simp
  linear_combination hlc

end RatFuncTwist

end DartLean
