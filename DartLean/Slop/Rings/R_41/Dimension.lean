module

public import DartLean.Slop.Rings.R_41.Properties
public import DartLean.Slop.Rings.R_41.Def
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Rings.R_41.Length
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Rings.R_41.Subsets
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Matrix

namespace DartLean

/-- **DART's recorded cardinality `32` for `RING_000041`.** -/
theorem R_41_fintypeCard_eq : Fintype.card R_41 = 32 := by
  rw [← Fintype.card_congr R_41.equivFive]
  decide

/-- `DIM_000003`, as a cardinal. -/
@[dart_ring_fact]
theorem R_41_card_eq : Cardinal.mk R_41 = 32 := by
  rw [Cardinal.mk_fintype, R_41_fintypeCard_eq]
  norm_cast

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000041`, the right-not-left Kasch
ring: **`0`** on both sides, recorded by DART as raw input.

`R_41` is finite, hence Artinian on both sides (`P_63_left_R_41`, `P_63_right_R_41`), so `T_544`
applies.

`R_41` is noncommutative, so the statement uses `ringClassicalKrullDim` (`Order.krullDim` of the
poset of prime two-sided ideals) rather than Mathlib's commutative-only `ringKrullDim`. -/
@[dart_ring_fact]
theorem R_41_krullDim_eq : ringClassicalKrullDim R_41 = 0 :=
  T_544 (Or.inl P_63_left_R_41)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_41_krullDim_op_eq : ringClassicalKrullDim R_41ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_41_krullDim_eq

/-- DART's `DIM_000002` (composition length) for `RING_000041`, **left** value: `5`. -/
@[dart_ring_fact]
theorem R_41_length_eq : Module.length R_41 R_41 = 5 := by
  have hcard : Nat.card R_41 = 32 := by rw [Nat.card_eq_fintype_card, R_41_fintypeCard_eq]
  refine le_antisymm ?_ ?_
  · have := length_le_of_card_lt_two_pow (R := R_41) (M := R_41) (n := 5)
      (by rw [hcard]; norm_num)
    simpa using this
  · have := le_length_of_strictMono (R := R_41) (M := R_41) (n := 5) _ R_41.chain_strictMono
    simpa using this

/-- DART's `DIM_000002` (composition length) for `RING_000041`, **right** value: `5`.

The upper bound is the same cardinality bound applied to `R_41ᵐᵒᵖ`; for the lower bound the four
ideals `R_41.L1 … L4` turn out to be **two-sided** (`L1_mul_right … L4_mul_right`: right
multiplication sends `M(0, b, c, d, e)` to `M(0, b a', c e', d e', e e')`), so the very same chain
serves on the right via `opIdealR`. -/
@[dart_ring_fact]
theorem R_41_length_op_eq : Module.length R_41ᵐᵒᵖ R_41ᵐᵒᵖ = 5 := by
  have hfin : Finite R_41ᵐᵒᵖ := Finite.of_equiv _ (MulOpposite.opEquiv (α := R_41))
  have hcard : Nat.card R_41ᵐᵒᵖ = 32 := by
    rw [Nat.card_congr (MulOpposite.opEquiv (α := R_41)).symm, Nat.card_eq_fintype_card,
      R_41_fintypeCard_eq]
  refine le_antisymm ?_ ?_
  · have := length_le_of_card_lt_two_pow (R := R_41ᵐᵒᵖ) (M := R_41ᵐᵒᵖ) (n := 5)
      (by rw [hcard]; norm_num)
    simpa using this
  · have := le_length_of_strictMono (R := R_41ᵐᵒᵖ) (M := R_41ᵐᵒᵖ) (n := 5) _
      R_41.chain_op_strictMono
    simpa using this

theorem R_41_jacobson_sq_eq_bot : Ring.jacobson R_41 ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  obtain ⟨a', b', c', d', e', rfl⟩ := R_41.exists_mk y
  rw [R_41_mem_jacobson_iff] at hx hy
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hy
  rw [Ideal.mem_bot, R_41.mk_mul_mk, ← R_41.mk_zero, R_41.mk_eq_mk_iff]
  simp

theorem R_41_jacobson_ne_bot : Ring.jacobson R_41 ≠ ⊥ := by
  intro h
  have : R_41.mk 0 1 0 0 0 ∈ Ring.jacobson R_41 := (R_41_mem_jacobson_iff _ _ _ _ _).2 ⟨rfl, rfl⟩
  rw [h, Ideal.mem_bot, ← R_41.mk_zero, R_41.mk_eq_mk_iff] at this
  exact absurd this.2.1 (by decide)

/-- **DART's `DIM_000007` for `RING_000041`**, left: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_41_loewyLength_eq : loewyLengthLeft R_41 = 2 :=
  loewyLengthLeft_eq_two_of_finite R_41_jacobson_sq_eq_bot R_41_jacobson_ne_bot

/-- **DART's `DIM_000007` for `RING_000041`**, right: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_41_loewyLength_op_eq : loewyLengthLeft R_41ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_finite R_41_jacobson_sq_eq_bot R_41_jacobson_ne_bot

/-! ### Global dimension and uniform dimension -/

/-- **`DIM_000004` (left) for `RING_000041`: global dimension `∞`.**  The radical element
`b = E₀₂` is a "loop" at the idempotent of the `a`-block: `R b ≅ R ⧸ ker α` is a summand of
`ker α` (via the `b`-coordinate), and `ker α` is not a summand of `R`. -/
@[dart_ring_fact]
theorem R_41_globalDimension_eq : globalDimension.{0} R_41 = ⊤ := by
  refine globalDimension_eq_top_of_loop_char R_41.α (fun k => ⟨R_41.mk k 0 0 0 0, rfl⟩)
    (v := R_41.mk 0 1 0 0 0) rfl ?_ ?_ ?_
    ((R_41.coord 0 2).comp (RingHom.ker R_41.α).subtype.toAddMonoidHom) ?_ rfl
  · rw [Ne, ← R_41.mk_zero, R_41.mk_eq_mk_iff]; decide
  · intro x hx
    obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
    rw [R_41.α_mk] at hx; subst hx
    rw [R_41.mk_mul_mk, ← R_41.mk_zero, R_41.mk_eq_mk_iff]; simp
  · intro x hx
    obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
    rw [R_41.α_mk] at hx; subst hx
    rw [R_41.mk_mul_mk, ← R_41.mk_zero, R_41.mk_eq_mk_iff]; simp
  · rintro r ⟨x, hx⟩
    change R_41.coord 0 2 (r * x) = R_41.α r * R_41.coord 0 2 x
    rw [RingHom.mem_ker] at hx
    obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
    obtain ⟨a', b', c', d', e', rfl⟩ := R_41.exists_mk r
    rw [R_41.α_mk] at hx; subst hx
    rw [R_41.mk_mul_mk, R_41.coord_mk_02, R_41.coord_mk_02, R_41.α_mk]; ring

/-- **`DIM_000004` (right) for `RING_000041`: global dimension `∞`** (Auslander: `R_41` is
Noetherian on both sides). -/
@[dart_ring_fact]
theorem R_41_globalDimension_op_eq : globalDimension.{0} R_41ᵐᵒᵖ = ⊤ := by
  have : IsNoetherianRing R_41ᵐᵒᵖ := isNoetherian_of_finite _ _
  rw [← globalDimension_eq_globalDimension_op, R_41_globalDimension_eq]

/-- **`DIM_000005` for `RING_000041`: weak global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_41_weakGlobalDim_eq : weakGlobalDim R_41 = ⊤ := by
  rw [← globalDimension_eq_weakGlobalDim, R_41_globalDimension_eq]

theorem R_41_boolean (r : R_41) : r * r - r ∈ Ring.jacobson R_41 := by
  rw [← SetLike.mem_coe, R_41_jacobson_eq]
  simp only [Set.mem_ofPred_eq, map_sub, map_mul]
  generalize R_41.α r = a
  generalize R_41.ε r = e
  revert a e; decide

/-- **`DIM_000006` (left) for `RING_000041`: uniform dimension `3`** (the left socle is `J`, with
`2³` elements). -/
@[dart_ring_fact]
theorem R_41_udim_eq : udim R_41 R_41 = 3 := by
  refine udim_self_eq_of_card_socle R_41_boolean ?_
  rw [← SetLike.coe_sort_coe, R_41_socle_eq, Nat.card_eq_fintype_card]
  rfl

/-- **`DIM_000006` (right) for `RING_000041`: uniform dimension `4`** (the right socle is
`{a = 0}`, with `2⁴` elements). -/
@[dart_ring_fact]
theorem R_41_udim_op_eq : udim R_41ᵐᵒᵖ R_41ᵐᵒᵖ = 4 := by
  refine udim_op_eq_of_card_socle R_41_boolean ?_
  rw [← SetLike.coe_sort_coe, R_41_socle_op_eq]
  refine (Nat.card_congr ((MulOpposite.opEquiv.symm).subtypeEquiv
      (q := fun x : R_41 => R_41.α x = 0) fun _ => Iff.rfl)).trans ?_
  rw [Nat.card_eq_fintype_card]
  rfl

end DartLean
