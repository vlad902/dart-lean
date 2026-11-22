module

public import DartLean.RingProperties.P_152.Def
public import DartLean.RingMetaProperty

@[expose] public section

/-! # Hand-written refutations for `P_152` (Boolean rings)

DaRT records `has_metaproperty: false` with no witness for `MP_1`, `MP_2`, `MP_12`, `MP_14`.
The witness throughout is `𝔽₂` (lifted to `Type u`): it is Boolean, but

* `M₂(𝔽₂)` is not — the matrix unit `E₀₁` squares to `0` (`MP_2`, hence `MP_1` by
  `MP_2_of_MP_1`);
* `𝔽₂[X]` and `𝔽₂⟦X⟧` are not — `X² ≠ X` (compare the coefficient of `X`). -/

namespace DartLean

universe u

/-- `𝔽₂` lifted to `Type u` is Boolean. -/
theorem P_152_ulift_zmod2 : (P_152.{u} : RingProperty).left (ULift.{u} (ZMod 2)) :=
  P_152.ulift_iff.{0, u}.mpr (show ∀ a : ZMod 2, a * a = a by decide)

@[dart_metaproperty]
theorem not_MP_14_P_152.{u'} : ¬ MP_14.{u'} P_152 := by
  intro h
  dsimp [MP_14] at h
  have hX := congrArg (PowerSeries.coeff 1) (h P_152_ulift_zmod2 PowerSeries.X)
  simp [← pow_two, PowerSeries.coeff_X_pow] at hX

/-- `PROP_000152` (Boolean) does not satisfy `METAPROP_000015` (finite-type commutative
algebras): `𝔽₂[X]` is a finite-type `𝔽₂`-algebra with `X² ≠ X`. -/
@[dart_metaproperty]
theorem not_MP_15_P_152.{u'} : ¬ MP_15.{u'} P_152 := by
  intro h
  dsimp [MP_15] at h
  have hX := congrArg (fun q => q.coeff 1)
    (h (R := ULift.{u'} (ZMod 2)) (Polynomial (ULift.{u'} (ZMod 2))) P_152_ulift_zmod2 Polynomial.X)
  simp [← pow_two, Polynomial.coeff_X_pow] at hX

end DartLean
