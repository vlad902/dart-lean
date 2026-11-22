module

public import DartLean.Slop.Rings.R_20.Def
public import DartLean.Slop.Triangular.TriangularLoewy
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.Rings.R_20.Properties
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.Length

@[expose] public section

namespace DartLean

section

/-! ## The constructible numbers are infinite-dimensional over `ℚ`

The field of constructible numbers contains `2^(1/2^j)` for every `j` (it is closed under square
roots), and

**`le_finrank_of_pow_eq_two`** — *if a number field `F` contains an `m`-th root of `2`, then
`m ≤ [F : ℚ]`* —

bounds every such exponent by the degree.  The proof of that bound is the norm argument: `N(β)^m =
N(2) = 2^d`, so the rational `N(β)` is a root of the monic integer polynomial `X^m - 2^d`, hence an
integer `z`; `|z| = 1` would force `d = 0`, so `|z| ≥ 2` and `2^m ≤ |z|^m = 2^d`. -/

open Polynomial in
/-- **If a number field contains an `m`-th root of `2` then `m ≤ [F : ℚ]`.** -/
theorem le_finrank_of_pow_eq_two {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    {β : F} {m : ℕ} (hm : 0 < m) (hβ : β ^ m = 2) : m ≤ Module.finrank ℚ F := by
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  set d := Module.finrank ℚ F with hdd
  have h2 : (2 : F) = algebraMap ℚ F 2 := by simp
  have hnorm : (Algebra.norm ℚ β) ^ m = (2 : ℚ) ^ d := by
    rw [← map_pow, hβ, h2, Algebra.norm_algebraMap]
  set q : ℚ := Algebra.norm ℚ β with hq
  have hint : IsIntegral ℤ q := by
    refine ⟨X ^ m - C ((2 : ℤ) ^ d), monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hnorm]
    simp
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hzq : (z : ℚ) = q := hz
  have hzm : (z : ℚ) ^ m = ((2 ^ d : ℤ) : ℚ) := by rw [hzq, hnorm]; push_cast; ring
  have hzm' : z ^ m = 2 ^ d := by exact_mod_cast hzm
  have hnat : z.natAbs ^ m = 2 ^ d := by
    have h := congrArg Int.natAbs hzm'
    simpa [Int.natAbs_pow] using h
  rcases Nat.lt_or_ge z.natAbs 2 with h | h
  · exfalso
    have hz2 : z.natAbs = 0 ∨ z.natAbs = 1 := by omega
    rcases hz2 with h0 | h1
    · rw [h0, zero_pow (by omega : m ≠ 0)] at hnat
      have := Nat.two_pow_pos d
      omega
    · rw [h1, one_pow] at hnat
      rcases Nat.pow_eq_one.mp hnat.symm with hc | hc <;> omega
  · have h1 : 2 ^ m ≤ z.natAbs ^ m := Nat.pow_le_pow_left h m
    rw [hnat] at h1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

/-! ## The constructible numbers are infinite-dimensional over `ℚ` -/

/-- The tower `2, √2, √√2, …` of iterated square roots of `2`. -/
noncomputable def sqrtTower : ℕ → ℝ
  | 0 => 2
  | (k + 1) => Real.sqrt (sqrtTower k)

theorem sqrtTower_nonneg : ∀ k, 0 ≤ sqrtTower k
  | 0 => by norm_num [sqrtTower]
  | (_ + 1) => Real.sqrt_nonneg _

theorem sqrtTower_pow (k : ℕ) : (sqrtTower k) ^ (2 ^ k) = 2 := by
  induction k with
  | zero => norm_num [sqrtTower]
  | succ k ih =>
    have hsq : sqrtTower (k + 1) ^ 2 = sqrtTower k :=
      Real.sq_sqrt (sqrtTower_nonneg k)
    calc sqrtTower (k + 1) ^ (2 ^ (k + 1))
        = (sqrtTower (k + 1) ^ 2) ^ (2 ^ k) := by rw [← pow_mul]; ring_nf
      _ = sqrtTower k ^ (2 ^ k) := by rw [hsq]
      _ = 2 := ih

theorem sqrtTower_mem : ∀ k, sqrtTower k ∈ R_17_subfield
  | 0 => by
      have h1 : (1 : ℝ) ∈ R_17_subfield := one_mem _
      have h2 : (1 : ℝ) + 1 ∈ R_17_subfield := add_mem h1 h1
      rw [show sqrtTower 0 = 2 from rfl, show (2 : ℝ) = 1 + 1 from by norm_num]
      exact h2
  | (k + 1) =>
      R_17_subfield_mem_constructibleSubfields _ (sqrtTower_mem k) (sqrtTower_nonneg k)

/-- The `2^k`-th root of `2`, as an element of `RING_000017`. -/
noncomputable def R_17_root (k : ℕ) : R_17 :=
  (⟨sqrtTower k, sqrtTower_mem k⟩ : R_17_subfield)

theorem R_17_root_pow (k : ℕ) : (R_17_root k) ^ (2 ^ k) = 2 := by
  apply Subtype.ext
  exact sqrtTower_pow k

/-- **The field of constructible numbers is not a finitely generated `ℚ`-vector space.** -/
theorem not_module_finite_rat_R_17 : ¬ Module.Finite ℚ R_17 := by
  intro h
  have hfd : FiniteDimensional ℚ R_17 := h
  set d := Module.finrank ℚ R_17 with hd
  have hle : 2 ^ d ≤ d :=
    le_finrank_of_pow_eq_two (F := R_17) (m := 2 ^ d) (Nat.two_pow_pos d) (R_17_root_pow d)
  exact absurd hle (by simpa using Nat.lt_two_pow_self (n := d))

/-! ## `DIM_000002` (composition length) for `RING_000020`: `∞` on the left, **`3` on the right**

`R_20 = [[ℚ, k], [0, k]]` with `k = R_17` the constructible numbers, so `length_triangular` /
`length_triangular_op` give

* **left** `ℓ(R_20) = ℓ_ℚ(k) + ℓ(ℚ) + ℓ(k) = ∞ + 1 + 1 = ∞` — `k` is infinite-dimensional as a
  `ℚ`-vector space;
* **right** `ℓ(R_20ᵐᵒᵖ) = ℓ_{kᵐᵒᵖ}(k) + ℓ(ℚᵐᵒᵖ) + ℓ(kᵐᵒᵖ) = 1 + 1 + 1 = 3` — as a *right*
  `k`-module the off-diagonal entry is `k` itself, hence simple.

This is DART's recorded `left_dimension = $\infty$`, `right_dimension = 3`, and it is the same
asymmetry that makes `R_20` right-but-not-left Artinian (`P_63_right_R_20`).

Both cells are proved here in full.  The left-hand cell rests on the single `ℚ`-dimension fact
`R_17_length_over_rat`, which is the `Module.length` repackaging of `not_module_finite_rat_R_17`:
the constructible numbers contain `2 ^ (1 / 2 ^ j)` for every `j`, and a number field containing an `m`-th root of `2` has degree at least `m`.
-/

/-- `ℓ_{kᵐᵒᵖ}(k) = 1`: the off-diagonal entry is simple as a right `k`-module. -/
theorem R_20_bimod_length_op : Module.length R_17ᵐᵒᵖ (TriBimod ℚ R_17 R_17) = 1 :=
  have : IsSimpleModule R_17ᵐᵒᵖ (TriBimod ℚ R_17 R_17) := isSimpleModule_op_self R_17
  Module.length_eq_one _ _

/-- The constructible numbers are **infinite-dimensional over `ℚ`**, so their composition length
as a `ℚ`-vector space is `∞`.

`k` contains `2 ^ (1 / 2 ^ j)` for every `j` (it is closed under square roots of nonnegative
elements), and `le_finrank_of_pow_eq_two` bounds `2 ^ j` by `[F : ℚ]` for any number field `F`
containing a `2 ^ j`-th root of `2`; hence `¬ Module.Finite ℚ k`
(`not_module_finite_rat_R_17`).  For a vector space that is exactly `rank ≥ ℵ₀`, i.e. length `⊤`. -/
theorem R_17_length_over_rat : Module.length ℚ R_17 = ⊤ := by
  rw [Module.length_eq_rank, Cardinal.toENat_eq_top, ← not_lt, Module.rank_lt_aleph0_iff]
  exact not_module_finite_rat_R_17

/-- `ℓ_ℚ(k) = ∞`. -/
theorem R_20_bimod_length : Module.length ℚ (TriBimod ℚ R_17 R_17) = ⊤ :=
  R_17_length_over_rat

end

/-- DART's `cardinality = ℵ₀` for `RING_000020`.  This is `4 · ℵ₀ = ℵ₀` on top of
`R_17_card_eq` (`Rings/R_17/Dimension.lean`). -/
@[dart_ring_fact]
theorem R_20_card_eq : Cardinal.mk R_20 = Cardinal.aleph0 :=
  have _hk : Countable R_17 := Cardinal.mk_le_aleph0_iff.mp (le_of_eq R_17_card_eq)
  have : Countable R_20 := inferInstanceAs (Countable ((ℚ × R_17) × R_17))
  Cardinal.mk_eq_aleph0 _

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000020 = [[ℚ, k], [0, k]]`
(`k` = the constructible numbers), the right-not-left Artinian triangular ring: **`0`** on both
sides, recorded by DART as raw input.

`R_20` is Artinian on the **right** only (`P_63_right_R_20`), which is exactly the disjunctive
hypothesis of `T_544` (`LOG_000544`, side code `4`).

`R_20` is noncommutative, so the statement uses `ringClassicalKrullDim` (`Order.krullDim` of the
poset of prime two-sided ideals) rather than Mathlib's commutative-only `ringKrullDim`. -/
@[dart_ring_fact]
theorem R_20_krullDim_eq : ringClassicalKrullDim R_20 = 0 :=
  T_544 (Or.inr P_63_right_R_20)

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_20_krullDim_op_eq : ringClassicalKrullDim R_20ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_20_krullDim_eq

/-- **DART's `DIM_000002` (composition length) for `RING_000020`, right value: `3`.** -/
@[dart_ring_fact]
theorem R_20_length_op_eq : Module.length R_20ᵐᵒᵖ R_20ᵐᵒᵖ = 3 := by
  change Module.length (Triangular ℚ R_17 R_17)ᵐᵒᵖ (Triangular ℚ R_17 R_17)ᵐᵒᵖ = 3
  rw [length_triangular_op ℚ R_17 R_17, R_20_bimod_length_op,
    length_self_eq_one_of_divisionRing ℚᵐᵒᵖ, length_self_eq_one_of_divisionRing R_17ᵐᵒᵖ]
  rfl

/-- **DART's `DIM_000002` (composition length) for `RING_000020`, left value: `∞`.** -/
@[dart_ring_fact]
theorem R_20_length_eq : Module.length R_20 R_20 = ⊤ := by
  change Module.length (Triangular ℚ R_17 R_17) (Triangular ℚ R_17 R_17) = ⊤
  rw [length_triangular ℚ R_17 R_17, R_20_bimod_length, top_add]

/-- **DART's `DIM_000007` for `RING_000020`**, left: Loewy length `2`. The radical is the
square-zero off-diagonal bimodule (`Triangular.loewyLengthLeft_eq_two_of_divisionRing`). -/
@[dart_ring_fact]
theorem R_20_loewyLength_eq : loewyLengthLeft R_20 = 2 :=
  Triangular.loewyLengthLeft_eq_two_of_divisionRing (A := ℚ) (B := R_17) (N := R_17)

/-- **DART's `DIM_000007` for `RING_000020`**, right: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_20_loewyLength_op_eq : loewyLengthLeft R_20ᵐᵒᵖ = 2 :=
  Triangular.loewyLengthRight_eq_two_of_divisionRing (A := ℚ) (B := R_17) (N := R_17)

section
/-- **DART's `DIM_000006` for `RING_000020`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_20_udim_op_eq : udim R_20ᵐᵒᵖ R_20ᵐᵒᵖ = 2 :=
  UDC.Tri.udim_op_eq_two (A := ℚ) (B := R_17) (N := R_17) (UDC.isUniform_top_of_divisionRing _)
    (UDC.isUniform_top_op_self R_17) fun a ha => ⟨1, by
      rw [Rat.smul_def, mul_one]
      exact_mod_cast ha⟩
end

end DartLean
