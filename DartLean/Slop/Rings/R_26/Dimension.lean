module

public import DartLean.Slop.Rings.R_26.Properties
public import DartLean.Slop.Rings.R_26.Def
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import DartLean.Slop.Rings.R_30.Dimension
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

/-- **DART's `cardinality = ℵ₀` for `RING_000026`** — `R_26 = ℤ × T` with `T` finite. -/
@[dart_ring_fact]
theorem R_26_card_eq : Cardinal.mk R_26 = ℵ₀ := Cardinal.mk_eq_aleph0 _

/-- DART's `DIM_000002` (composition length) for `RING_000026`: `∞`.  `R_26` is not semilocal (`not_P_24_R_26`), and an Artinian ring is semilocal. -/
@[dart_ring_fact]
theorem R_26_length_eq : Module.length R_26 R_26 = ⊤ :=
  length_self_eq_top_of_not_P_24 not_P_24_R_26

/-- DART's `DIM_000002` (composition length) for `RING_000026`, **right** value: `∞`.
`P_24` (semilocal) is symmetric, so the same refutation covers `R_26ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_26_length_op_eq : Module.length R_26ᵐᵒᵖ R_26ᵐᵒᵖ = ⊤ :=
  length_op_eq_top_of_not_P_24 not_P_24_R_26

/-- **DART's `DIM_000001` for `RING_000026`: `1`.**  `R_26 ≃+* R_30` (`R_26_ringEquiv_R_30`),
which has classical Krull dimension `1` (`R_30_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_26_krullDim_eq : ringClassicalKrullDim R_26 = 1 := by
  rw [ringClassicalKrullDim_eq_of_ringEquiv R_26_ringEquiv_R_30, R_30_krullDim_eq]

/-- **`DIM_000004` (left) for `RING_000026`: global dimension `2`**, transported from
`R_30 = [[ℤ, F₂], [0, F₂]]` along `R_26_ringEquiv_R_30` (`R_30_globalDimension_eq`). -/
@[dart_ring_fact]
theorem R_26_globalDimension_eq : globalDimension.{0} R_26 = 2 := by
  rw [globalDimension_eq_of_ringEquiv R_26_ringEquiv_R_30, R_30_globalDimension_eq]

/-- **`DIM_000004` (right) for `RING_000026`: global dimension `2`** (`R_30_globalDimension_op_eq`
along the opposite of `R_26_ringEquiv_R_30`). -/
@[dart_ring_fact]
theorem R_26_globalDimension_op_eq : globalDimension.{0} R_26ᵐᵒᵖ = 2 := by
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.op R_26_ringEquiv_R_30),
    R_30_globalDimension_op_eq]

/-- **`DIM_000005` for `RING_000026`: weak global dimension `2`** (`R_26` is left Noetherian, so
weak and global dimension agree). -/
@[dart_ring_fact]
theorem R_26_weakGlobalDim_eq : weakGlobalDim R_26 = 2 := by
  have : IsNoetherianRing R_26 := P_64_left_R_26
  rw [← globalDimension_eq_weakGlobalDim, R_26_globalDimension_eq]

section
/-- **DART's `DIM_000006` for `RING_000026`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_26_udim_eq : udim R_26 R_26 = 2 := by
  rw [udim_ringEquiv R_26_ringEquiv_R_30]
  refine UDC.Tri.udim_eq_two (A := ℤ) (B := ZMod 2) (N := R_30N)
    (ProdUniform.isUniform_top_of_isDomain ℤ) ?_ fun b hb => ⟨R_30N.of 1, ?_⟩
  · refine UDC.isUniformSubmodule_of_forall top_ne_bot fun x _ y _ hx hy => ⟨1, 1, ?_, ?_⟩
    · have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      rw [one_smul, one_smul]
      exact (h1 x hx).trans (h1 y hy).symm
    · rwa [one_smul]
  · change ((1 : ZMod 2) * b : ZMod 2) ≠ 0
    rwa [one_mul]
end

section
/-- **DART's `DIM_000006` for `RING_000026`**, right: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_26_udim_op_eq : udim R_26ᵐᵒᵖ R_26ᵐᵒᵖ = 3 := by
  rw [udim_ringEquiv (RingEquiv.op R_26_ringEquiv_R_30)]
  exact R_30_udim_op_eq
end

end DartLean
