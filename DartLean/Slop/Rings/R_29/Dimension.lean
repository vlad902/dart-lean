module

public import DartLean.Slop.Rings.R_29.Def
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Rings.R_29.Subsets
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular

@[expose] public section

/-!
# Dimensions of `R_29`

Composition length, cardinality, global dimension and uniform dimension.
-/

namespace DartLean

/-! ## `DIM_000002` (composition length) for `RING_000029`: `5` on both sides

Osofsky's `32`-element ring is the triangular ring `R_29 = [[ℤ/(4), (2)], [0, ℤ/(4)]]`, so
`length_triangular` / `length_triangular_op` reduce both DART cells to three lengths over the
corners:

  `ℓ(R_29) = ℓ_{ℤ/(4)}((2)) + ℓ(ℤ/(4)) + ℓ(ℤ/(4)) = 1 + 2 + 2 = 5`,

and identically on the right (both corners are `ℤ/(4)`, and the off-diagonal `(2) ≅ ℤ/(2)` is
simple on either side because it has only two elements).  `ℓ(ℤ/(4)) = 2` is the chain
`0 ⊂ (2) ⊂ ℤ/(4)` squeezed against the cardinality bound `2² = 4`.

Consistency check: `2 ^ 5 = 32 = |R_29|`, and indeed every composition factor here is `𝔽₂`.
-/

/-- **`ℓ(ℤ/(4)) = 2`**: the chain `0 ⊂ (2) ⊂ ℤ/(4)` against the cardinality bound. -/
theorem length_zmod_four : Module.length (ZMod 4) (ZMod 4) = 2 := by
  have hcard : Nat.card (ZMod 4) = 4 := by simp
  refine le_antisymm ?_ ?_
  · have := length_le_of_card_lt_two_pow (R := ZMod 4) (M := ZMod 4) (n := 2)
      (by rw [hcard]; norm_num)
    simpa using this
  · have hchain : StrictMono (![(⊥ : Ideal (ZMod 4)), Ideal.span {2}, ⊤]) := by
      refine Fin.strictMono_iff_lt_succ.mpr ?_
      intro i
      fin_cases i
      · change (⊥ : Ideal (ZMod 4)) < Ideal.span {2}
        refine bot_lt_iff_ne_bot.mpr ?_
        rw [Ne, Ideal.span_singleton_eq_bot]
        decide
      · change (Ideal.span {(2 : ZMod 4)}) < ⊤
        refine lt_top_iff_ne_top.mpr ?_
        rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
        rintro ⟨c, hc⟩
        revert hc
        revert c
        decide
    have := le_length_of_strictMono (R := ZMod 4) (M := ZMod 4) (n := 2) _ hchain
    simpa using this

theorem length_zmod_four_op : Module.length (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ = 2 := by
  rw [length_op_eq_length (ZMod 4), length_zmod_four]

namespace R_29

instance : Finite (TriBimod (ZMod 4) (ZMod 4) R_29N) := inferInstanceAs (Finite R_29N)

instance : Nontrivial (TriBimod (ZMod 4) (ZMod 4) R_29N) := inferInstanceAs (Nontrivial R_29N)

theorem bimod_card : Nat.card (TriBimod (ZMod 4) (ZMod 4) R_29N) = 2 := by
  change Nat.card (ZMod 2) = 2
  simp

end R_29

/-- The off-diagonal entry `(2)/(4) ≅ ℤ/(2)` is a simple left `ℤ/(4)`-module. -/
theorem R_29_bimod_length : Module.length (ZMod 4) (TriBimod (ZMod 4) (ZMod 4) R_29N) = 1 :=
  length_eq_one_of_card_lt_four (by rw [R_29.bimod_card]; norm_num)

/-- The off-diagonal entry is also simple as a **right** `ℤ/(4)`-module. -/
theorem R_29_bimod_length_op :
    Module.length (ZMod 4)ᵐᵒᵖ (TriBimod (ZMod 4) (ZMod 4) R_29N) = 1 :=
  length_eq_one_of_card_lt_four (by rw [R_29.bimod_card]; norm_num)

/-- **DART's `cardinality = 32` for `RING_000029`** — `4 · 4 · 2`. -/
theorem R_29_fintypeCard_eq : Fintype.card R_29 = 32 :=
  show Fintype.card ((ZMod 4 × ZMod 4) × R_29N) = 32 from rfl

@[dart_ring_fact]
theorem R_29_card_eq : Cardinal.mk R_29 = 32 := by
  rw [Cardinal.mk_fintype, R_29_fintypeCard_eq]
  rfl

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000029`: **`0`** on both
sides, which DART deduces by *"Logic (rings) 544: has Krull dimension (classical) 0 <=== ring is
Artinian on the left or right"*.  That rule is `T_544`, and the Artinian input is
`P_63_left_R_29` (the ring is finite).

Mathlib's `ringKrullDim` is commutative-only, so this uses `ringClassicalKrullDim` — the
`Order.krullDim` of the poset of prime *two-sided* ideals — which
`ringClassicalKrullDim_eq_ringKrullDim` shows agrees with `ringKrullDim` on commutative rings. -/
@[dart_ring_fact]
theorem R_29_krullDim_eq : ringClassicalKrullDim R_29 = 0 :=
  T_544 (Or.inl P_63_left_R_29)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_29_krullDim_op_eq : ringClassicalKrullDim R_29ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_29_krullDim_eq

/-- DART's `DIM_000002` (composition length) for `RING_000029`, **left** value: `5`. -/
@[dart_ring_fact]
theorem R_29_length_eq : Module.length R_29 R_29 = 5 := by
  change Module.length (Triangular (ZMod 4) (ZMod 4) R_29N)
    (Triangular (ZMod 4) (ZMod 4) R_29N) = 5
  rw [length_triangular (ZMod 4) (ZMod 4) R_29N, R_29_bimod_length, length_zmod_four]
  rfl

/-- DART's `DIM_000002` (composition length) for `RING_000029`, **right** value: `5`. -/
@[dart_ring_fact]
theorem R_29_length_op_eq : Module.length R_29ᵐᵒᵖ R_29ᵐᵒᵖ = 5 := by
  change Module.length (Triangular (ZMod 4) (ZMod 4) R_29N)ᵐᵒᵖ
    (Triangular (ZMod 4) (ZMod 4) R_29N)ᵐᵒᵖ = 5
  rw [length_triangular_op (ZMod 4) (ZMod 4) R_29N, R_29_bimod_length_op, length_zmod_four_op]
  rfl

theorem R_29_jacobson_sq_eq_bot : Ring.jacobson R_29 ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  simp only [Ideal.mem_bot, R_29_mem_jacobson_iff] at ha hb ⊢
  obtain ⟨a1, a2, an, rfl⟩ := R_29.exists_mk a
  obtain ⟨b1, b2, bn, rfl⟩ := R_29.exists_mk b
  simp only [R_29.fst_mk] at ha hb
  rw [R_29.mk_mul_mk, ← R_29.mk_zero, R_29.mk_eq_mk_iff]
  revert a1 a2 an b1 b2 bn
  decide

theorem R_29_jacobson_ne_bot : Ring.jacobson R_29 ≠ ⊥ := by
  intro h
  have : R_29.mk 0 0 1 ∈ Ring.jacobson R_29 := by
    rw [R_29_mem_jacobson_iff]; simp
  rw [h, Ideal.mem_bot, ← R_29.mk_zero, R_29.mk_eq_mk_iff] at this
  exact absurd this.2.2 (by decide)

/-- **DART's `DIM_000007` for `RING_000029`**, left: Loewy length `2` (`J² = 0 ≠ J`). -/
@[dart_ring_fact]
theorem R_29_loewyLength_eq : loewyLengthLeft R_29 = 2 :=
  loewyLengthLeft_eq_two_of_finite R_29_jacobson_sq_eq_bot R_29_jacobson_ne_bot

/-- **DART's `DIM_000007` for `RING_000029`**, right: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_29_loewyLength_op_eq : loewyLengthLeft R_29ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_finite R_29_jacobson_sq_eq_bot R_29_jacobson_ne_bot

/-! ### Global dimension and uniform dimension -/

namespace R_29

/-- The `(0,0)` corner reduced mod `2`, a ring homomorphism `R_29 → 𝔽₂`. -/
def χ : R_29 →+* ZMod 2 where
  toFun x := R_29cast x.fst.1
  map_one' := by rw [← mk_one, fst_mk]; rfl
  map_mul' x y := by
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    obtain ⟨a', b', n', rfl⟩ := exists_mk y
    rw [mk_mul_mk, fst_mk, fst_mk, fst_mk, map_mul]
  map_zero' := by rw [← mk_zero, fst_mk]; rfl
  map_add' x y := by
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    obtain ⟨a', b', n', rfl⟩ := exists_mk y
    rw [mk_add_mk, fst_mk, fst_mk, fst_mk, map_add]

@[simp] theorem χ_mk (a b : ZMod 4) (n : ZMod 2) : χ (mk a b n) = R_29cast a := by
  change R_29cast (mk a b n).fst.1 = _
  rw [fst_mk]

theorem half_add (a a' : ZMod 4) (ha : R_29cast a = 0) (ha' : R_29cast a' = 0) :
    (((a + a').val / 2 : ℕ) : ZMod 2) =
      ((a.val / 2 : ℕ) : ZMod 2) + ((a'.val / 2 : ℕ) : ZMod 2) := by
  revert a a'; decide

theorem half_mul (a a' : ZMod 4) (ha : R_29cast a = 0) :
    (((a' * a).val / 2 : ℕ) : ZMod 2) = R_29cast a' * ((a.val / 2 : ℕ) : ZMod 2) := by
  revert a a'; decide

/-- On `ker χ` (even `(0,0)` corner), half of the `(0,0)` corner, as an additive map. -/
def β : RingHom.ker χ →+ ZMod 2 where
  toFun x := ((x.val.fst.1.val / 2 : ℕ) : ZMod 2)
  map_zero' := rfl
  map_add' x y := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    rw [RingHom.mem_ker] at hx hy
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    obtain ⟨a', b', n', rfl⟩ := exists_mk y
    change ((((mk a b n + mk a' b' n').fst.1).val / 2 : ℕ) : ZMod 2) =
      (((mk a b n).fst.1.val / 2 : ℕ) : ZMod 2) + (((mk a' b' n').fst.1.val / 2 : ℕ) : ZMod 2)
    rw [mk_add_mk]
    simp only [fst_mk, χ_mk] at hx hy ⊢
    exact half_add a a' hx hy

end R_29

/-- **`DIM_000004` (left) for `RING_000029`: global dimension `∞`.**  The element `2 E₀₀` is a
"loop" at the first diagonal idempotent: `R · 2E₀₀ ≅ R ⧸ ker χ` is a summand of `ker χ`, which is
not a summand of `R`. -/
@[dart_ring_fact]
theorem R_29_globalDimension_eq : globalDimension.{0} R_29 = ⊤ := by
  refine globalDimension_eq_top_of_loop_char R_29.χ
    (fun k => ⟨R_29.mk (k.val : ZMod 4) 0 0, by revert k; decide⟩)
    (v := R_29.mk 2 0 0) (by rw [R_29.χ_mk]; rfl) ?_ ?_ ?_ R_29.β ?_ ?_
  · rw [Ne, ← R_29.mk_zero, R_29.mk_eq_mk_iff]; decide
  · intro x hx
    obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
    rw [R_29.χ_mk] at hx
    rw [R_29.mk_mul_mk, ← R_29.mk_zero, R_29.mk_eq_mk_iff]
    revert a b n; decide
  · intro x hx
    obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
    rw [R_29.χ_mk] at hx
    rw [R_29.mk_mul_mk, ← R_29.mk_zero, R_29.mk_eq_mk_iff]
    revert a b n; decide
  · rintro r ⟨x, hx⟩
    rw [RingHom.mem_ker] at hx
    obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
    obtain ⟨a', b', n', rfl⟩ := R_29.exists_mk r
    change ((((R_29.mk a' b' n' * R_29.mk a b n).fst.1).val / 2 : ℕ) : ZMod 2) =
      R_29.χ (R_29.mk a' b' n') * (((R_29.mk a b n).fst.1.val / 2 : ℕ) : ZMod 2)
    rw [R_29.mk_mul_mk]
    simp only [R_29.fst_mk, R_29.χ_mk] at hx ⊢
    exact R_29.half_mul a a' hx
  · change (((R_29.mk 2 0 0).fst.1.val / 2 : ℕ) : ZMod 2) = 1
    rw [R_29.fst_mk]; rfl

/-- **`DIM_000004` (right) for `RING_000029`: global dimension `∞`** (Auslander). -/
@[dart_ring_fact]
theorem R_29_globalDimension_op_eq : globalDimension.{0} R_29ᵐᵒᵖ = ⊤ := by
  have : IsNoetherianRing R_29 := isNoetherian_of_finite _ _
  have : IsNoetherianRing R_29ᵐᵒᵖ := isNoetherian_of_finite _ _
  rw [← globalDimension_eq_globalDimension_op, R_29_globalDimension_eq]

/-- **`DIM_000005` for `RING_000029`: weak global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_29_weakGlobalDim_eq : weakGlobalDim R_29 = ⊤ := by
  have : IsNoetherianRing R_29 := isNoetherian_of_finite _ _
  rw [← globalDimension_eq_weakGlobalDim, R_29_globalDimension_eq]

theorem R_29_boolean (r : R_29) : r * r - r ∈ Ring.jacobson R_29 := by
  obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk r
  rw [R_29_mem_jacobson_iff, sub_eq_add_neg, R_29.mk_mul_mk]
  have : -R_29.mk a b n = R_29.mk (-a) (-b) (-n) := by
    refine (neg_eq_of_add_eq_zero_left ?_)
    rw [R_29.mk_add_mk, ← R_29.mk_zero, R_29.mk_eq_mk_iff]
    refine ⟨by simp, by simp, ?_⟩
    simp only [neg_add_cancel]
  rw [this, R_29.mk_add_mk, R_29.fst_mk]
  have h : ∀ a : ZMod 4, (a * a + -a).val % 2 = 0 := by decide
  exact ⟨h a, h b⟩

/-- **`DIM_000006` (left) for `RING_000029`: uniform dimension `3`** (left socle `J`, `2³`
elements). -/
@[dart_ring_fact]
theorem R_29_udim_eq : udim R_29 R_29 = 3 := by
  refine udim_self_eq_of_card_socle R_29_boolean ?_
  rw [← SetLike.coe_sort_coe, R_29_socle_eq, Nat.card_eq_fintype_card]
  rfl

/-- **`DIM_000006` (right) for `RING_000029`: uniform dimension `3`** (right socle `J`). -/
@[dart_ring_fact]
theorem R_29_udim_op_eq : udim R_29ᵐᵒᵖ R_29ᵐᵒᵖ = 3 := by
  refine udim_op_eq_of_card_socle R_29_boolean ?_
  rw [← SetLike.coe_sort_coe, R_29_socle_op_eq]
  refine (Nat.card_congr ((MulOpposite.opEquiv.symm).subtypeEquiv
      (q := fun x : R_29 => x.fst.1.val % 2 = 0 ∧ x.fst.2.val % 2 = 0) fun _ => Iff.rfl)).trans ?_
  rw [Nat.card_eq_fintype_card]
  rfl

end DartLean
