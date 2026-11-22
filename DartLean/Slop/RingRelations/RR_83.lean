module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_175.Def
public import DartLean.Slop.Rings.R_101.Def

@[expose] public section

namespace DartLean

namespace RR_83

/-- The image of `X` in `ℚ(x)`. -/
noncomputable def y0 : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X

theorem y0_ne_zero : y0 ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (h.trans (map_zero _).symm))

/-- `y0` as a unit of the field `ℚ(x)`. -/
noncomputable def y0u : (RatFunc ℚ)ˣ := (isUnit_iff_ne_zero.mpr y0_ne_zero).unit

theorem y0u_val : (y0u : RatFunc ℚ) = y0 :=
  IsUnit.unit_spec _

/-- `ℚ[x, x⁻¹] → ℚ(x)`, `x ↦ x`, `x⁻¹ ↦ x⁻¹`. -/
noncomputable def toRatFunc : LaurentPolynomial ℚ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) y0u

/-- Evaluating a polynomial at (the image of) `X` recovers the structure map: both sides are
`ℚ`-algebra homomorphisms `ℚ[x] →ₐ[ℚ] ℚ(x)` and they agree by induction, since evaluating at `X`
is trivial on constants and commutes with multiplying by `X`. -/
theorem eval₂_y0 (p : Polynomial ℚ) :
    Polynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) y0 p = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
  induction p using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.eval₂_C]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X, ih, show y0 = algebraMap _ _ Polynomial.X from rfl]
      simp [map_mul]

theorem toRatFunc_toLaurent (p : Polynomial ℚ) :
    toRatFunc (Polynomial.toLaurent p) = algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
  rw [toRatFunc, LaurentPolynomial.eval₂_toLaurent]
  change Polynomial.eval₂ (algebraMap ℚ (RatFunc ℚ)) (y0u : RatFunc ℚ) p = _
  rw [y0u_val, eval₂_y0]

theorem toRatFunc_injective : Function.Injective toRatFunc := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (Polynomial.X : Polynomial ℚ))]
  intro x y
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent,
    toRatFunc_toLaurent, toRatFunc_toLaurent, Polynomial.toLaurent_injective.eq_iff,
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).eq_iff]

end RR_83

/-- `RINGRELATION_000083`: `RING_000175` (`ℚ[x, x⁻¹]`) `SUBRING_OF` `RING_000101` (`ℚ(x)`).
The map is Mathlib's `LaurentPolynomial.eval₂` at the unit `x ∈ ℚ(x)`; it agrees with the
structure map on `ℚ[x] ↪ ℚ[x, x⁻¹]`, so injectivity follows from injectivity of
`ℚ[x] ↪ ℚ[x, x⁻¹]` and of `ℚ[x] ↪ ℚ(x)`. -/
@[dart_ring_rel]
theorem RR_83 : SubringOf R_175 R_101 :=
  ⟨RR_83.toRatFunc, RR_83.toRatFunc_injective⟩

end DartLean
