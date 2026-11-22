module

public import DartLean.Slop.Dimension.KrullDimFamilies
public import DartLean.Slop.Rings.R_95.PrimeCases
public import DartLean.Slop.Rings.R_69.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingRelations.RR_48

@[expose] public section

namespace DartLean

/-- DART's recorded cardinality `ℵ₀`. -/
@[dart_ring_fact]
theorem R_95_card_eq : Cardinal.mk R_95 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 R_95

/-- DART's `DIM_000002` (composition length) for `RING_000095`: `∞`.  The coordinate
idempotents `Pi.single n 1` lie in `EvConst S_95` (they are eventually `0`) and give a strictly
increasing chain of ideals, so `R_95` is not Noetherian, hence not Artinian. -/
@[dart_ring_fact]
theorem R_95_length_eq : Module.length R_95 R_95 = ⊤ :=
  length_self_eq_top_of_piSingle (R := R_95) (D := ℚ)
    (Subring.subtype (EvConst S_95))
    (fun n => ⟨Pi.single n 1, evZero_subset_EvConst ⟨n + 1, fun i hi =>
      Pi.single_eq_of_ne (by omega) 1⟩⟩)
    (fun _ => rfl)

/-- DART's `DIM_000002` (composition length) for `RING_000095`, **right** value: `∞`.
`R_95` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_95_length_op_eq : Module.length R_95ᵐᵒᵖ R_95ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_95]; exact R_95_length_eq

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
