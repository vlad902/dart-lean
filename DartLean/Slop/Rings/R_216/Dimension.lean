module

public import DartLean.Slop.Rings.R_216.Basic
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Polynomial.MvPolynomialSqZeroDims
public import DartLean.Slop.ChainConditions.UdimRingEquiv

@[expose] public section

/-! # Dimensions of `RING_000216 = 𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²` -/

namespace DartLean

/-- Krull dimension `0`: the nil maximal ideal is the only prime. -/
@[dart_ring_fact]
theorem R_216_krullDim_eq : ringClassicalKrullDim R_216 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm ?_ Order.krullDim_nonneg
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]
  infer_instance

/-- `R_216 ≅ 𝔽₂ ⋉ 𝔽₂⁴` has `2 · 2⁴ = 32` elements. -/
@[dart_ring_fact]
theorem R_216_card_eq : Cardinal.mk R_216 = 32 := by
  have : Fintype R_216 := Fintype.ofFinite _
  rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, R_216.natCard_eq]
  norm_num

/-- Composition length `5 = 4 + 1`: `R_216 ≅ 𝔽₂ ⋉ 𝔽₂⁴`. -/
@[dart_ring_fact]
theorem R_216_length_eq : Module.length R_216 R_216 = 5 :=
  (MvPolynomialSqZero.length_eq (σ := Fin 4) (k := ZMod 2)).trans (by norm_num)

/-- Right composition length `5` (`R_216` is commutative). -/
@[dart_ring_fact]
theorem R_216_length_op_eq : Module.length R_216ᵐᵒᵖ R_216ᵐᵒᵖ = 5 := by
  rw [length_op_eq_length R_216, R_216_length_eq]

/-- Uniform dimension `4`: the socle is `𝔪 ≅ 𝔽₂⁴`, a direct sum of four simple ideals. -/
@[dart_ring_fact]
theorem R_216_udim_eq : udim R_216 R_216 = 4 :=
  (MvPolynomialSqZero.udim_eq (σ := Fin 4) (k := ZMod 2)).trans (by norm_num)

/-- Right uniform dimension `4` (`R_216` is commutative). -/
@[dart_ring_fact]
theorem R_216_udim_op_eq : udim R_216ᵐᵒᵖ R_216ᵐᵒᵖ = 4 := by
  rw [← udim_ringEquiv (RingEquiv.toOpposite R_216), R_216_udim_eq]

/-- Loewy length `2`: `𝔪² = 0 ≠ 𝔪`. -/
@[dart_ring_fact]
theorem R_216_loewyLength_eq : loewyLengthLeft R_216 = 2 :=
  MvPolynomialSqZero.loewyLengthLeft_eq (σ := Fin 4) (k := ZMod 2)

/-- Right Loewy length `2` (`R_216` is commutative). -/
@[dart_ring_fact]
theorem R_216_loewyLength_op_eq : loewyLengthLeft R_216ᵐᵒᵖ = 2 :=
  (loewyLengthLeft_ringEquiv (RingEquiv.toOpposite R_216)).symm.trans R_216_loewyLength_eq

end DartLean
