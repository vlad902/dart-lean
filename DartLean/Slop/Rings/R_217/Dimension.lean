module

public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Rings.R_217.Def
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Triangular.TriangularUniform
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

namespace DartLean

/-- **DART's `cardinality = 8` for `RING_000217`** — `2 · 2 · 2`. -/
theorem R_217_fintypeCard_eq : Fintype.card R_217 = 8 :=
  show Fintype.card ((ZMod 2 × ZMod 2) × R_217N) = 8 from rfl

@[dart_ring_fact]
theorem R_217_card_eq : Cardinal.mk R_217 = 8 := by
  rw [Cardinal.mk_fintype, R_217_fintypeCard_eq]
  rfl

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000217`: **`0`** on both
sides, which DART deduces by *"Logic (rings) 544: has Krull dimension (classical) 0 <=== ring is
Artinian on the left or right"*.  That rule is `T_544`, and the Artinian input is
`P_63_left_R_217` (the ring is finite).

Mathlib's `ringKrullDim` is commutative-only, so this uses `ringClassicalKrullDim` — the
`Order.krullDim` of the poset of prime *two-sided* ideals — which
`ringClassicalKrullDim_eq_ringKrullDim` shows agrees with `ringKrullDim` on commutative rings. -/
@[dart_ring_fact]
theorem R_217_krullDim_eq : ringClassicalKrullDim R_217 = 0 :=
  T_544 (Or.inl P_63_left_R_217)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_217_krullDim_op_eq : ringClassicalKrullDim R_217ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_217_krullDim_eq

instance : Finite (TriBimod (ZMod 2) (ZMod 2) R_217N) := inferInstanceAs (Finite (ZMod 2))

instance : Nontrivial (TriBimod (ZMod 2) (ZMod 2) R_217N) := inferInstanceAs (Nontrivial (ZMod 2))

theorem R_217_bimod_card : Nat.card (TriBimod (ZMod 2) (ZMod 2) R_217N) = 2 := by
  change Nat.card (ZMod 2) = 2
  simp

/-- **DART's `DIM_000002` for `RING_000217`**, left: `ℓ(T_2(𝔽₂)) = 1 + 1 + 1 = 3`. -/
@[dart_ring_fact]
theorem R_217_length_eq : Module.length R_217 R_217 = 3 := by
  change Module.length (Triangular (ZMod 2) (ZMod 2) R_217N)
    (Triangular (ZMod 2) (ZMod 2) R_217N) = 3
  rw [length_triangular (ZMod 2) (ZMod 2) R_217N,
    length_eq_one_of_card_lt_four (R := ZMod 2) (by rw [R_217_bimod_card]; norm_num),
    length_self_eq_one_of_divisionRing (ZMod 2)]
  rfl

/-- **DART's `DIM_000002` for `RING_000217`**, right: `3`. -/
@[dart_ring_fact]
theorem R_217_length_op_eq : Module.length R_217ᵐᵒᵖ R_217ᵐᵒᵖ = 3 := by
  change Module.length (Triangular (ZMod 2) (ZMod 2) R_217N)ᵐᵒᵖ
    (Triangular (ZMod 2) (ZMod 2) R_217N)ᵐᵒᵖ = 3
  rw [length_triangular_op (ZMod 2) (ZMod 2) R_217N,
    length_eq_one_of_card_lt_four (R := (ZMod 2)ᵐᵒᵖ) (by rw [R_217_bimod_card]; norm_num),
    length_self_eq_one_of_divisionRing (ZMod 2)ᵐᵒᵖ]
  rfl

theorem R_217_jacobson_sq_eq_bot : Ring.jacobson R_217 ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [R_217_mem_jacobson_iff] at ha hb
  obtain ⟨a1, a2, an, rfl⟩ := R_217.exists_mk a
  obtain ⟨b1, b2, bn, rfl⟩ := R_217.exists_mk b
  simp only [R_217.fst_mk, Prod.mk_eq_zero] at ha hb
  obtain ⟨rfl, rfl⟩ := ha
  obtain ⟨rfl, rfl⟩ := hb
  rw [R_217.mk_mul_mk]
  simp

/-- **DART's `DIM_000007` for `RING_000217`**, left: Loewy length `2` (`J² = 0 ≠ J`). -/
@[dart_ring_fact]
theorem R_217_loewyLength_eq : loewyLengthLeft R_217 = 2 :=
  loewyLengthLeft_eq_two_of_finite R_217_jacobson_sq_eq_bot R_217_jacobson_ne_bot

/-- **DART's `DIM_000007` for `RING_000217`**, right: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_217_loewyLength_op_eq : loewyLengthLeft R_217ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_finite R_217_jacobson_sq_eq_bot R_217_jacobson_ne_bot

/-- `_RR = colOne ⊕ colTwo`, a direct sum of two uniform left ideals. -/
theorem R_217_isUniformSum_two : IsUniformSum 2 (⊤ : Submodule R_217 R_217) := by
  refine Triangular.isUniformSum_two_top (A := ZMod 2) (B := ZMod 2) (N := R_217N) ?_ ?_ ?_
  · decide
  · decide
  · decide

/-- **DART's `DIM_000006` for `RING_000217`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_217_udim_eq : udim R_217 R_217 = 2 :=
  udim_eq_of_isUniformSum R_217_isUniformSum_two isEssential_top

/-- **DART's `DIM_000006` for `RING_000217`**, right: `2`, because `R_217` is anti-automorphic
(`P_162_R_217`). -/
@[dart_ring_fact]
theorem R_217_udim_op_eq : udim R_217ᵐᵒᵖ R_217ᵐᵒᵖ = 2 := by
  obtain ⟨φ⟩ := P_162_R_217
  rw [← udim_ringEquiv φ]
  exact R_217_udim_eq

end DartLean
