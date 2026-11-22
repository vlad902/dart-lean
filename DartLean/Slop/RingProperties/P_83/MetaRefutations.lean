module

public import DartLean.Slop.Rings.R_100030.Def
public import DartLean.Slop.Rings.R_100021.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_122.Completion
public import DartLean.Slop.Rings.R_122.Properties
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.PowerSeries.PowerSeriesInjective
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_83`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000083` does not satisfy `METAPROP_000009` (localization;
every non-zero-divisor is a unit): `R = A ⋉ k` for `A = k⟦x⟧⟦y⟧`, `k = A ⧸ 𝔪`, is local and every non-unit `r` has
`(0, 1) · r = 0`, so `R` has the property; `T = R[1/(x, 0)]` embeds in `Frac A`
(`idIota_injective`), so it is a domain in which `(y, 0)` is a nonzero non-unit.
Engine: `DartLean/Slop/Rings/R_100030/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_83.{u} : ¬ MP_9.{u} P_83 :=
  fun h => not_P_83_nlIdealLoc (h (Submonoid.powers idS) P_83_nlIdeal)

/-- **Centres — REFUTED.**  `R = [[∏_p 𝔽_p, ∏_p 𝔽_p], [0, ℤ]]` is co-Hopfian, its centre `ℤ` is not
(`DartLean/Slop/Rings/R_100021/Def.lean`). -/
@[dart_metaproperty]
theorem not_MP_10_P_83.{u} : ¬ MP_10.{u} P_83 := R_100021.not_MP_10

section

universe u
open PowerSeries

/-- **`R⟦X⟧` is never co-Hopfian**, for any nontrivial ring `R`: `X` has zero left annihilator
(`eq_zero_of_mul_X_eq_zero`) but is not a unit (its constant coefficient is `0`). -/
theorem not_P_83_powerSeries {R : Type u} [Ring R] [Nontrivial R] : ¬ P_83.left R⟦X⟧ := by
  intro h
  obtain ⟨g, hg⟩ := (h X fun y hy => eq_zero_of_mul_X_eq_zero hy).exists_right_inv
  have h0 : (0 : R) = 1 := by
    have h1 := congrArg constantCoeff hg
    simp only [map_mul, constantCoeff_X, zero_mul, map_one] at h1
    exact h1
  exact zero_ne_one h0

/-- A field is co-Hopfian: a nonzero element of a field is a unit, and `0` fails the hypothesis
(`1 * 0 = 0` with `1 ≠ 0`). -/
theorem P_83_qWitness : P_83.left QWitness.{u} := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hne
  · exact absurd (hx 1 (by simp)) one_ne_zero
  · exact isUnit_iff_ne_zero.mpr hne

end

section

universe u

/-- On a commutative ring, principal injectivity forces co-Hopficity: for a non-zero-divisor `x`,
"divide by `x`" is a well-defined map `(x) → R`, and an extension `g` gives `x · g(1) = 1`. -/
theorem P_83_of_P_95_of_comm {R : Type u} [CommRing R] (h : P_95.left R) : P_83.left R := by
  intro x hx
  have hinj : Function.Injective (LinearMap.toSpanSingleton R R x) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hx a (by simpa [smul_eq_mul] using ha)
  let e := LinearEquiv.ofInjective _ hinj
  have hrange : Ideal.span {x} = LinearMap.range (LinearMap.toSpanSingleton R R x) :=
    LinearMap.span_singleton_eq_range R R x
  let f : (Ideal.span {x} : Ideal R) →ₗ[R] R :=
    e.symm.toLinearMap ∘ₗ (LinearEquiv.ofEq _ _ hrange).toLinearMap
  obtain ⟨g, hg⟩ := h x f
  have hfx : f ⟨x, Ideal.mem_span_singleton_self x⟩ = 1 := by
    change e.symm _ = 1
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [e])
  have h1 : x * g 1 = 1 := by
    rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one,
      hg x (Ideal.mem_span_singleton_self x), hfx]
  exact IsUnit.of_mul_eq_one (g 1) h1

end

end DartLean
