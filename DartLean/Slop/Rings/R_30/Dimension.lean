module

public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Rings.R_30.GlobalDim
public import DartLean.Slop.Triangular.TriangularCornerReflect
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import DartLean.Slop.Triangular.TriangularUniform
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.PID
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Radicals.SemilocalRefutations

@[expose] public section

/-!
# Dimensions of `R_30 = [[ℤ, ℤ/2], [0, ℤ/2]]`

Right uniform dimension, cardinality and related dimension facts.
-/

namespace DartLean

/-! ## Right uniform dimension of `R_30 = [[ℤ, ℤ/2], [0, ℤ/2]]`

`2ℤ` kills the off-diagonal `ℤ/2`, so the first row is *not* uniform: it contains the independent
right ideals `[[2ℤ, 0], [0, 0]]` and `[[0, ℤ/2], [0, 0]]`.  With the second row `[[0, 0], [0, ℤ/2]]`
these give an essential direct sum of three uniform right ideals (a nonzero `[[a, n], [0, 0]]` with
`a ≠ 0` multiplies into `[[2ℤ, 0], [0, 0]]` by `[[2, 0], [0, 0]]`). -/

namespace R_30

open MulOpposite

/-- `2ℤ`, as a right ideal of `ℤ`. -/
noncomputable def twoZ : Submodule ℤᵐᵒᵖ ℤᵐᵒᵖ := Submodule.span ℤᵐᵒᵖ {op 2}

theorem mem_twoZ {a : ℤ} : op a ∈ twoZ ↔ 2 ∣ a := by
  rw [twoZ, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.unop, ?_⟩
    have := congrArg unop hc
    simpa [mul_comm] using this.symm
  · rintro ⟨c, rfl⟩
    exact ⟨op c, by rw [smul_eq_mul, ← op_mul, mul_comm]⟩

theorem twoZ_kill : ∀ a : ℤ, op a ∈ twoZ → ∀ n : R_30N, a • n ∈ (⊥ : Submodule (ZMod 2)ᵐᵒᵖ R_30N) := by
  intro a ha n
  obtain ⟨c, rfl⟩ := mem_twoZ.mp ha
  rw [Submodule.mem_bot, mul_smul]
  rw [two_smul]
  exact CharTwo.add_self_eq_zero (R := ZMod 2) (c • n : R_30N)

theorem isUniform_twoZ : IsUniformSubmodule twoZ := by
  have hZ : IsUniformSubmodule (⊤ : Submodule ℤᵐᵒᵖ ℤᵐᵒᵖ) :=
    ProdUniform.isUniform_top_of_isDomain ℤᵐᵒᵖ
  refine hZ.of_le le_top ?_
  rw [twoZ, Ne, Submodule.span_singleton_eq_bot]
  decide

theorem isUniform_N : IsUniformSubmodule (⊤ : Submodule (ZMod 2)ᵐᵒᵖ R_30N) :=
  UDC.isUniform_top_op_self (ZMod 2)

end R_30

open CategoryTheory

/-- DART's `cardinality = ℵ₀` for `RING_000030`. -/
@[dart_ring_fact]
theorem R_30_card_eq : Cardinal.mk R_30 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

/-- **DART's `DIM_000004` for `RING_000030`, left cell: `gl.dim R_30 = 2`.** -/
@[dart_ring_fact]
theorem R_30_globalDimension_eq : globalDimension.{0} R_30 = 2 :=
  globalDimension_eq_two R_30 R_30.lIdeal_hasProjectiveDimensionLE_one R_30.lJ_not_projective

/-- **DART's `DIM_000004` for `RING_000030`, right cell: `gl.dim R_30ᵐᵒᵖ = 2`.** -/
@[dart_ring_fact]
theorem R_30_globalDimension_op_eq : globalDimension.{0} R_30ᵐᵒᵖ = 2 :=
  globalDimension_eq_two R_30ᵐᵒᵖ R_30.rIdeal_hasProjectiveDimensionLE_one R_30.rK_not_projective

/-- DART's `DIM_000002` (composition length) for `RING_000030`: `∞`.  The `(1,1)`-entry
is a surjection onto `ℤ` (`Triangular.not_P_63_of_corner`), and `ℤ` is not Artinian. -/
@[dart_ring_fact]
theorem R_30_length_eq : Module.length R_30 R_30 = ⊤ :=
  length_self_eq_top
    (Triangular.not_P_63_of_corner (A := ℤ) (B := ZMod 2) (N := R_30N) DartLean.SemilocalRefute.not_isArtinianRing_int)

/-- DART's `DIM_000002` (composition length) for `RING_000030`, **right** value: `∞`.
`length_triangular_op` gives `ℓ(R_30ᵐᵒᵖ) = ℓ_{(ZMod 2)ᵐᵒᵖ}(N) + (ℓ(ℤᵐᵒᵖ) + ℓ((ZMod 2)ᵐᵒᵖ))`, and
the `(1,1)`-summand `ℓ(ℤᵐᵒᵖ) = ℓ(ℤ)` is already `∞`. -/
@[dart_ring_fact]
theorem R_30_length_op_eq : Module.length R_30ᵐᵒᵖ R_30ᵐᵒᵖ = ⊤ := by
  change Module.length (Triangular ℤ (ZMod 2) R_30N)ᵐᵒᵖ (Triangular ℤ (ZMod 2) R_30N)ᵐᵒᵖ = ⊤
  rw [length_triangular_op ℤ (ZMod 2) R_30N, length_op_eq_length ℤ, length_int_eq_top]
  simp

/-- `_RR = colOne ⊕ colTwo`, a direct sum of two uniform left ideals. -/
theorem R_30_isUniformSum_two : IsUniformSum 2 (⊤ : Submodule R_30 R_30) := by
  refine Triangular.isUniformSum_two_top (A := ℤ) (B := ZMod 2) (N := R_30N) ?_ ?_ ?_
  · intro a a' ha ha'
    exact ⟨a', a, mul_comm a' a, mul_ne_zero ha' ha⟩
  · intro b n hb hn
    let : DecidableEq R_30N := inferInstanceAs (DecidableEq (ZMod 2))
    revert b n
    decide
  · intro n n' hn hn'
    have h : ∀ n n' : ZMod 2, n ≠ 0 → n' ≠ 0 → n = n' := by decide
    have hnn : n = n' := h n n' hn hn'
    subst hnn
    exact ⟨1, 1, rfl, by simpa using hn⟩

/-- **DART's `DIM_000006` for `RING_000030`**, left: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_30_udim_eq : udim R_30 R_30 = 2 :=
  udim_eq_of_isUniformSum R_30_isUniformSum_two isEssential_top

/-- **DART's `DIM_000001` for `RING_000030`: `1`.**  `[[ℤ, ℤ/2], [0, ℤ/2]]` has the classical
Krull dimension of its diagonal `ℤ × ℤ/2`, i.e. `max 1 0`. -/
@[dart_ring_fact]
theorem R_30_krullDim_eq : ringClassicalKrullDim R_30 = 1 := by
  change ringClassicalKrullDim (Triangular ℤ (ZMod 2) R_30N) = 1
  rw [ringClassicalKrullDim_triangular_comm, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ
    Int.not_isField, ringKrullDim_eq_zero_of_field]
  norm_num

section
open R_30 MulOpposite in
/-- **DART's `DIM_000006` for `RING_000030`**, right: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_30_udim_op_eq : udim R_30ᵐᵒᵖ R_30ᵐᵒᵖ = 3 :=
  UDC.Tri.udim_op_eq_three_of_kill (A := ℤ) (B := ZMod 2) (N := R_30N)
    (UDC.isUniform_top_of_divisionRing _) isUniform_N twoZ_kill isUniform_twoZ
    fun a ha => ⟨2, mem_twoZ.mpr (dvd_mul_left 2 a), mul_ne_zero ha two_ne_zero⟩
end

end DartLean
