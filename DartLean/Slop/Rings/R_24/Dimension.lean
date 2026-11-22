module

public import DartLean.Slop.Rings.R_24.Properties
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Rings.R_24.Subsets
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- DART's `DIM_000003` (cardinality) for `RING_000024`: **`8192 = 2¹³`**, on the left and on the
right.  `R_24` is a `13`-dimensional `𝔽₂`-algebra (`R_24.lc_bijective`: the words
`1, x, y, z, xy, yx, yz, zy, zx, xz, xzy, yxz, zyx` are a basis), matching DART's note. -/
theorem R_24_natCard_eq : Nat.card R_24 = 8192 := by
  rw [← Nat.card_eq_of_bijective _ R_24.lc_bijective]
  simp

/-- `DIM_000003`, as a cardinal. -/
@[dart_ring_fact]
theorem R_24_card_eq : Cardinal.mk R_24 = 8192 := by
  rw [← Nat.cast_card, R_24_natCard_eq]
  norm_cast

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000024`, Marks' reversible
non-symmetric ring: **`0`** on both sides, recorded by DART as raw input.

`R_24` is finite, hence Artinian on both sides (`P_63_left_R_24`, `P_63_right_R_24`), so `T_544` applies directly — much
cheaper than going through the local structure (`P_23_R_24`) and the nilpotence of the maximal
ideal.

`R_24` is noncommutative, so the statement uses `ringClassicalKrullDim` (`Order.krullDim` of the
poset of prime two-sided ideals) rather than Mathlib's commutative-only `ringKrullDim`. -/
@[dart_ring_fact]
theorem R_24_krullDim_eq : ringClassicalKrullDim R_24 = 0 :=
  T_544 (Or.inl P_63_left_R_24)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_24_krullDim_op_eq : ringClassicalKrullDim R_24ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_24_krullDim_eq

theorem R_24_natCard_eq_pow : Nat.card R_24 = 2 ^ 13 := R_24_natCard_eq.trans (by norm_num)

theorem R_24_boolean : ∀ r : R_24, r * r - r ∈ Ring.jacobson R_24 := by
  intro r
  rw [R_24_jacobson_eq]
  refine R_24.mem_W_one_of_aug_eq_zero ?_
  rw [map_sub, map_mul]
  exact (by decide : ∀ t : ZMod 2, t * t - t = 0) _

/-- **DART's `DIM_000002` for `RING_000024`**, left: `13` (`|R| = 2^13`, residue field `𝔽₂`). -/
@[dart_ring_fact]
theorem R_24_length_eq : Module.length R_24 R_24 = 13 :=
  length_self_eq_of_boolean R_24_boolean R_24_natCard_eq_pow

/-- **DART's `DIM_000002` for `RING_000024`**, right: `13`. -/
@[dart_ring_fact]
theorem R_24_length_op_eq : Module.length R_24ᵐᵒᵖ R_24ᵐᵒᵖ = 13 :=
  length_op_eq_of_boolean R_24_boolean R_24_natCard_eq_pow

theorem R_24_mem_jacobson_pow_le_W : ∀ (k : ℕ) {x : R_24}, x ∈ Ring.jacobson R_24 ^ (k + 1) →
    x ∈ R_24.W (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx' : x ∈ Ring.jacobson R_24 := mem_pow_one.1 (by simpa using hx)
    rw [R_24_jacobson_eq] at hx'
    exact hx'
  | succ k ih =>
    intro x hx
    refine mem_pow_succ_induction (k := k + 1) (P := fun x => x ∈ R_24.W (k + 1 + 1))
      (fun x y hx hy => Submodule.add_mem _ hx hy) (fun a ha b hb => ?_) hx
    have hb' : b ∈ R_24.W 1 := by rw [R_24_jacobson_eq] at hb; exact hb
    exact R_24.W_mul (k + 1) 1 (Submodule.mul_mem_mul (ih ha) hb')

theorem R_24_jacobson_pow_four : Ring.jacobson R_24 ^ 4 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have := R_24_mem_jacobson_pow_le_W 3 hx
  rw [R_24.W_four_eq_bot, Submodule.mem_bot] at this
  exact (Submodule.mem_bot R_24).2 this

theorem R_24_jacobson_pow_three_ne_bot : Ring.jacobson R_24 ^ 3 ≠ ⊥ := by
  intro h
  have hg : ∀ i, R_24.gen i ∈ Ring.jacobson R_24 := fun i => by
    rw [R_24_jacobson_eq]; exact R_24.gen_mem_W_one i
  have hmem : R_24.gen 0 * R_24.gen 2 * R_24.gen 1 ∈ Ring.jacobson R_24 ^ 3 :=
    mul_mem_pow_succ (k := 2) (mul_mem_pow_succ (k := 1) (mem_pow_one.2 (hg 0)) (hg 2)) (hg 1)
  rw [h, Submodule.mem_bot] at hmem
  exact DartLean.R_24.gen_xzy_ne_zero hmem

/-- **DART's `DIM_000007` for `RING_000024`**, left: Loewy length `4`. -/
@[dart_ring_fact]
theorem R_24_loewyLength_eq : loewyLengthLeft R_24 = 4 := by
  have := loewyLengthLeft_eq_succ_of_finite (R := R_24) (n := 3)
    (by simpa using R_24_jacobson_pow_four) R_24_jacobson_pow_three_ne_bot
  simpa using this

/-- **DART's `DIM_000007` for `RING_000024`**, right: Loewy length `4`. -/
@[dart_ring_fact]
theorem R_24_loewyLength_op_eq : loewyLengthLeft R_24ᵐᵒᵖ = 4 := by
  rw [← loewyLengthRight_eq_loewyLengthLeft_op]
  have := loewyLengthRight_eq_succ_of_finite (R := R_24) (n := 3)
    (by simpa using R_24_jacobson_pow_four) R_24_jacobson_pow_three_ne_bot
  simpa using this

/-- `R_24` has a nonzero nonunit (the generator `x`, an augmentation-zero element). -/
theorem R_24_exists_ne_zero_not_isUnit : ∃ x : R_24, x ≠ 0 ∧ ¬ IsUnit x := by
  have hne : R_24.gen 0 ≠ 0 := by
    obtain ⟨ψ, hψ⟩ := R_24.exists_psiA
    intro h
    have := hψ 0
    rw [h, map_zero] at this
    have h2 := congrFun (congrFun this 0) 1
    simp [R_24.gA, R_24.m3_01] at h2
  exact exists_ne_zero_not_isUnit_of_isNilpotent
    (R_24.isNilpotent_of_aug_eq_zero (R_24.aug_gen 0)) hne

/-- **`DIM_000004` left for `RING_000024`: global dimension `∞`.**  `R_24` is a left Artinian
local ring with `J ≠ 0`, so Walker's theorem (Chatters–Hajarnavis 10.6) rules out finite global
dimension. -/
@[dart_ring_fact]
theorem R_24_globalDimension_eq : globalDimension.{0} R_24 = ⊤ := by
  have : IsArtinianRing R_24 := P_63_left_R_24
  exact globalDimension_eq_top_of_isArtinianRing_of_isLocalRing R_24 R_24_exists_ne_zero_not_isUnit

/-- **`DIM_000004` right for `RING_000024`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_24_globalDimension_op_eq : globalDimension.{0} R_24ᵐᵒᵖ = ⊤ := by
  have : IsArtinianRing R_24ᵐᵒᵖ := P_63_right_R_24
  exact globalDimension_op_eq_top_of_isArtinianRing_op_of_isLocalRing R_24
    R_24_exists_ne_zero_not_isUnit

/-- **`DIM_000005` for `RING_000024`: weak global dimension `∞`** (left Noetherian, so weak and
left global dimension agree). -/
@[dart_ring_fact]
theorem R_24_weakGlobalDim_eq : weakGlobalDim R_24 = ⊤ := by
  have : IsArtinianRing R_24 := P_63_left_R_24
  rw [← globalDimension_eq_weakGlobalDim]
  exact R_24_globalDimension_eq

/-! ### Uniform dimension

Both socles are `span{xy, yz, zx, xzy, yxz, zyx}` (`R_24_mem_socle_iff_co`,
`R_24_op_mem_socle_iff_co`), with `2⁶` elements, and every simple module has two elements, so
`udim = 6` on both sides. -/

theorem R_24.card_socP : Nat.card {x : R_24 // R_24.SocP x} = 2 ^ 6 := by
  rw [← Nat.card_congr (R_24.basisEquiv.subtypeEquiv
      (p := fun v : Fin 13 → ZMod 2 =>
        v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 ∧ v 7 = 0 ∧ v 9 = 0)
      (q := R_24.SocP) fun v => by
        have hv : R_24.coeffs (R_24.basisEquiv v) = v := R_24.basisEquiv.symm_apply_apply v
        simp only [R_24.SocP, R_24.co_apply, hv]),
    Nat.card_eq_fintype_card]
  decide +kernel

/-- **`DIM_000006` (left) for `RING_000024`: uniform dimension `6`.** -/
@[dart_ring_fact]
theorem R_24_udim_eq : udim R_24 R_24 = 6 := by
  refine udim_self_eq_of_card_socle R_24_boolean ?_
  rw [← R_24.card_socP]
  exact Nat.card_congr (Equiv.subtypeEquivRight R_24_mem_socle_iff_co)

/-- **`DIM_000006` (right) for `RING_000024`: uniform dimension `6`.** -/
@[dart_ring_fact]
theorem R_24_udim_op_eq : udim R_24ᵐᵒᵖ R_24ᵐᵒᵖ = 6 := by
  refine udim_op_eq_of_card_socle R_24_boolean ?_
  rw [← R_24.card_socP]
  exact Nat.card_congr ((MulOpposite.opEquiv.symm.subtypeEquiv
    (q := fun x : R_24 => MulOpposite.op x ∈ Ring.socle R_24ᵐᵒᵖ) fun x => by simp).trans
    (Equiv.subtypeEquivRight R_24_op_mem_socle_iff_co))

end DartLean
