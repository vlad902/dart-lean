module

public import DartLean.Slop.Rings.R_23.Def
public import DartLean.Slop.Polynomial.MvPolynomialSqZeroDims
public import DartLean.Slop.ChainConditions.UdimRingEquiv

@[expose] public section

/-!
# Dimensions of `R_23 = 𝔽₂[x, y]/(x, y)²`

Cardinality, composition length, Loewy length and uniform dimension, all specialized from
`DartLean.MvPolynomialSqZero` (`R_23 ≅ 𝔽₂ ⋉ 𝔽₂²`, socle `𝔪 ≅ 𝔽₂²`, `𝔪² = 0 ≠ 𝔪`).
-/

namespace DartLean

/-- `R_23 ≅ 𝔽₂³` as a set. -/
@[dart_ring_fact]
theorem R_23_card_eq : Cardinal.mk R_23 = 8 := by
  rw [← Cardinal.mk_congr coordEquiv_23, Cardinal.mk_fintype]
  norm_num

/-- DART's `DIM_000002` (composition length) for `RING_000023`, **left** value: `3 = 2 + 1`. -/
@[dart_ring_fact]
theorem R_23_length_eq : Module.length R_23 R_23 = 3 :=
  (MvPolynomialSqZero.length_eq (σ := Fin 2) (k := ZMod 2)).trans (by norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000023`, **right** value: `3`. -/
@[dart_ring_fact]
theorem R_23_length_op_eq : Module.length R_23ᵐᵒᵖ R_23ᵐᵒᵖ = 3 := by
  rw [length_op_eq_length R_23, R_23_length_eq]

/-- **DART's `DIM_000007` for `RING_000023`**, left: Loewy length `2` (`J² = 0 ≠ J`). -/
@[dart_ring_fact]
theorem R_23_loewyLength_eq : loewyLengthLeft R_23 = 2 :=
  MvPolynomialSqZero.loewyLengthLeft_eq (σ := Fin 2) (k := ZMod 2)

/-- **DART's `DIM_000006` for `RING_000023`**, left: uniform dimension `2` (the socle is
`𝔪 ≅ 𝔽₂²`).  The ring is commutative, so this is also the right cell. -/
@[dart_ring_fact]
theorem R_23_udim_eq : udim R_23 R_23 = 2 :=
  (MvPolynomialSqZero.udim_eq (σ := Fin 2) (k := ZMod 2)).trans (by norm_num)

end DartLean
