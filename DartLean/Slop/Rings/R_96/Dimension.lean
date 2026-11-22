module

public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.KrullDimFamilies
public import DartLean.Slop.Rings.R_96.PrimeCases
public import Mathlib.RingTheory.KrullDimension.Field
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

namespace DartLean

/-- DART's recorded cardinality `ℵ₀`. -/
@[dart_ring_fact]
theorem R_96_card_eq : Cardinal.mk R_96 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_96

/-- `S_96 ≅ ℤ`. -/
noncomputable def intEquivS96 : ℤ ≃+* S_96 :=
  RingEquiv.ofBijective intToS96
    ⟨fun _ _ h => Int.cast_injective (α := ℚ) (congrArg Subtype.val h), intToS96_surjective⟩

/-- **`ringKrullDim R_96 = 1`** (`DIM_000001`): `R_96 = R(ℚ, ℤ)`, and
`dim R(D, S) = max (dim D) (dim S)` (`EvConst.ringKrullDim_eq`); here `dim ℚ = 0` and
`dim ℤ = 1`. -/
@[dart_ring_fact]
theorem R_96_krullDim_eq : ringClassicalKrullDim R_96 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (EvConst S_96) = 1
  rw [EvConst.ringKrullDim_eq, ringKrullDim_eq_zero_of_field,
    ← ringKrullDim_eq_of_ringEquiv intEquivS96,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  decide

end DartLean
