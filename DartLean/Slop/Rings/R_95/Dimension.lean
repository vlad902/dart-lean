module

public import DartLean.Slop.Dimension.KrullDimFamilies
public import DartLean.Slop.Rings.R_95.PrimeCases
public import DartLean.Slop.Rings.R_69.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingRelations.RR_48
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

namespace DartLean

/-- DART's recorded cardinality `ℵ₀`. -/
@[dart_ring_fact]
theorem R_95_card_eq : Cardinal.mk R_95 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_95

/-- `S_95 ≅ ℤ_(2)`. -/
noncomputable def R69EquivS95 : R_69 ≃+* S_95 :=
  RingEquiv.ofBijective R69toS95
    ⟨fun _ _ h => R_69toRat_injective (congrArg Subtype.val h), R69toS95_surjective⟩

/-- **`ringKrullDim R_95 = 1`** (`DIM_000001`): `R_95 = R(ℚ, ℤ_(2))`, and
`dim R(D, S) = max (dim D) (dim S)` (`EvConst.ringKrullDim_eq`); here `dim ℚ = 0` and
`dim ℤ_(2) = 1`. -/
@[dart_ring_fact]
theorem R_95_krullDim_eq : ringClassicalKrullDim R_95 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (EvConst S_95) = 1
  rw [EvConst.ringKrullDim_eq, ringKrullDim_eq_zero_of_field,
    ← ringKrullDim_eq_of_ringEquiv R69EquivS95, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_69_krullDim_eq)]
  decide

end DartLean
