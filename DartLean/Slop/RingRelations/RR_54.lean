module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_101.Def
public import DartLean.Slop.Rings.R_3.Def
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

namespace DartLean

namespace RR_54

/-- Liouville's constant is transcendental over `ℤ` (`transcendental_liouvilleNumber`), hence
over `ℚ` too (`IsFractionRing.isAlgebraic_iff`, `ℚ` being the fraction field of `ℤ`). -/
theorem transcendental_rat : Transcendental ℚ (liouvilleNumber 2) := by
  have h : Transcendental ℤ (liouvilleNumber 2) := transcendental_liouvilleNumber (le_refl 2)
  exact fun hc => h ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hc)

/-- `ℚ[X] → ℝ`, evaluation at Liouville's constant; injective since that constant is
transcendental over `ℚ`. -/
noncomputable def polyToReal : Polynomial ℚ →+* ℝ :=
  (Polynomial.aeval (liouvilleNumber 2) : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom

theorem polyToReal_injective : Function.Injective polyToReal :=
  transcendental_iff_injective.mp transcendental_rat

/-- The embedding `ℚ(x) ↪ ℝ`, from the universal property of the fraction field `RatFunc ℚ` of
`ℚ[X]`, lifting `polyToReal`. -/
noncomputable def emb : RatFunc ℚ →+* ℝ := IsFractionRing.lift polyToReal_injective

end RR_54

/-- `RINGRELATION_000054`: `RING_000101` (ℚ(x)) `SUBRING_OF` `RING_000003` (ℝ). `RR_54.emb` is a
ring hom out of the field `ℚ(x)`, hence injective. -/
@[dart_ring_rel]
theorem RR_54 : SubringOf R_101 R_3 := ⟨RR_54.emb, RingHom.injective _⟩

end DartLean
