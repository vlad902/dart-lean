module

public import DartLean.Slop.Rings.R_170.Def
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Rings.R_170.Subsets
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- DART's recorded cardinality `16` (`DIM_000003`). -/
theorem R_170_natCard_eq : Nat.card R_170 = 16 := by
  have hbij : Function.Bijective (fun v : Fin 4 → ZMod 2 => c170 (v 0) (v 1) (v 2) (v 3)) :=
    ⟨c170_injective, fun x => by
      obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
      exact ⟨![a, p, r, s], rfl⟩⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  simp

/-- `DIM_000003`, as a cardinal. -/
@[dart_ring_fact]
theorem R_170_card_eq : Cardinal.mk R_170 = 16 := by
  rw [← Nat.cast_card, R_170_natCard_eq]
  norm_cast

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_0000170`: **`0`**, recorded by DART
on both sides with reason *"Logic (rings) 544: has Krull dimension (classical) 0 <=== ring is
Artinian on the left or right"*.  That rule is `T_544`, and the Artinian input is
`P_63_left_R_170` (the ring is finite).

Mathlib's `ringKrullDim` is commutative-only and `R_170` is noncommutative, so this uses
`ringClassicalKrullDim`, which `ringClassicalKrullDim_eq_ringKrullDim` shows agrees with it on
commutative rings. -/
@[dart_ring_fact]
theorem R_170_krullDim_eq : ringClassicalKrullDim R_170 = 0 :=
  T_544 (Or.inl P_63_left_R_170)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`), so this is the same statement read in `R_170ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_170_krullDim_op_eq : ringClassicalKrullDim R_170ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_170_krullDim_eq

theorem R_170_jacobson_sq_eq_bot : Ring.jacobson R_170 ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hx' : x ∈ U_170 := by rw [← R_170_jacobson_eq]; exact hx
  have hy' : y ∈ U_170 := by rw [← R_170_jacobson_eq]; exact hy
  exact U_170_mul_eq_zero hx' hy'

theorem R_170_jacobson_ne_bot : Ring.jacobson R_170 ≠ ⊥ := by
  intro h
  have := R_170.eP_mem_jacobson
  rw [h, Ideal.mem_bot] at this
  exact R_170.eP_ne_zero this

/-- **DART's `DIM_000007` for `RING_000170`**, left: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_170_loewyLength_eq : loewyLengthLeft R_170 = 2 :=
  loewyLengthLeft_eq_two_of_finite R_170_jacobson_sq_eq_bot R_170_jacobson_ne_bot

/-- **DART's `DIM_000007` for `RING_000170`**, right: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_170_loewyLength_op_eq : loewyLengthLeft R_170ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_finite R_170_jacobson_sq_eq_bot R_170_jacobson_ne_bot

theorem R_170_boolean : ∀ r : R_170, r * r - r ∈ Ring.jacobson R_170 := by
  intro r
  have : r * r - r ∈ U_170 := by
    rw [mem_U_170_iff]
    constructor
    · rw [map_sub, map_mul]; exact (by decide : ∀ t : ZMod 2, t * t - t = 0) _
    · rw [map_sub, map_mul]; exact (by decide : ∀ t : ZMod 2, t * t - t = 0) _
  rw [← SetLike.mem_coe, R_170_jacobson_eq]; exact this

/-- **DART's `DIM_000002` for `RING_000170`**, left: `4` (`|R| = 2^4`). -/
@[dart_ring_fact]
theorem R_170_length_eq : Module.length R_170 R_170 = 4 :=
  length_self_eq_of_boolean R_170_boolean (R_170_natCard_eq.trans (by norm_num))

/-- **DART's `DIM_000002` for `RING_000170`**, right: `4`. -/
@[dart_ring_fact]
theorem R_170_length_op_eq : Module.length R_170ᵐᵒᵖ R_170ᵐᵒᵖ = 4 :=
  length_op_eq_of_boolean R_170_boolean (R_170_natCard_eq.trans (by norm_num))

/-- `U_170` (the strictly upper triangular part) has `2²` elements. -/
theorem U_170_natCard : Nat.card U_170 = 2 ^ 2 := by
  have hU : U_170 = Set.range (fun ps : ZMod 2 × ZMod 2 => c170 0 ps.1 0 ps.2) := by
    ext x
    exact ⟨fun ⟨p, s, h⟩ => ⟨(p, s), h.symm⟩, fun ⟨ps, h⟩ => ⟨ps.1, ps.2, h.symm⟩⟩
  have hinj : Function.Injective (fun ps : ZMod 2 × ZMod 2 => c170 0 ps.1 0 ps.2) := by
    intro ps qs h
    obtain ⟨-, h1, -, h2⟩ := c170_eq_iff.mp h
    exact Prod.ext h1 h2
  rw [hU, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card]
  rfl

/-- **`DIM_000006` (left) for `RING_000170`: uniform dimension `2`** (the left socle is `U_170`). -/
@[dart_ring_fact]
theorem R_170_udim_eq : udim R_170 R_170 = 2 := by
  refine udim_self_eq_of_card_socle R_170_boolean ?_
  rw [← SetLike.coe_sort_coe, R_170_socle_eq]
  exact U_170_natCard

/-- **`DIM_000006` (right) for `RING_000170`: uniform dimension `2`** (the right socle is
`op '' U_170`). -/
@[dart_ring_fact]
theorem R_170_udim_op_eq : udim R_170ᵐᵒᵖ R_170ᵐᵒᵖ = 2 := by
  refine udim_op_eq_of_card_socle R_170_boolean ?_
  rw [← SetLike.coe_sort_coe, R_170_socle_op_eq,
    Nat.card_image_of_injective MulOpposite.op_injective]
  exact U_170_natCard

end DartLean
