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

/-- DART's `DIM_000002` (composition length) for `RING_000096`: `∞`.  The coordinate
idempotents `Pi.single n 1` lie in `EvConst S_96` (they are eventually `0`) and give a strictly
increasing chain of ideals, so `R_96` is not Noetherian, hence not Artinian. -/
@[dart_ring_fact]
theorem R_96_length_eq : Module.length R_96 R_96 = ⊤ :=
  length_self_eq_top_of_piSingle (R := R_96) (D := ℚ)
    (Subring.subtype (EvConst S_96))
    (fun n => ⟨Pi.single n 1, evZero_subset_EvConst ⟨n + 1, fun i hi =>
      Pi.single_eq_of_ne (by omega) 1⟩⟩)
    (fun _ => rfl)

/-- DART's `DIM_000002` (composition length) for `RING_000096`, **right** value: `∞`.
`R_96` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_96_length_op_eq : Module.length R_96ᵐᵒᵖ R_96ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_96]; exact R_96_length_eq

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
