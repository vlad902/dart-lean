module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_2.Def
public import DartLean.Slop.Rings.R_69.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000045`: `RING_000069` (ℤ_(2)) `SUBRING_OF` `RING_000002` (ℚ). `R_69`, a
localization of the domain `ℤ` at a prime's complement, has fraction field `FractionRing ℤ`
(the `IsFractionRing (Localization.AtPrime p) (FractionRing R)` instance), which is abstractly
`ℚ` (`FractionRing.algEquiv`); the structure map into a fraction field is always injective. -/
@[dart_ring_rel]
theorem RR_45 : SubringOf R_69 R_2 := by
  let : IsFractionRing ℤ R_2 := Rat.isFractionRing
  let e : FractionRing ℤ ≃+* R_2 :=
    IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors ℤ) (T := nonZeroDivisors ℤ)
      (FractionRing ℤ) R_2 (RingEquiv.refl ℤ) (by simp)
  refine ⟨e.toRingHom.comp (algebraMap (Localization.AtPrime m_69) (FractionRing ℤ)), ?_⟩
  exact e.injective.comp (IsFractionRing.injective (Localization.AtPrime m_69) (FractionRing ℤ))

end DartLean
