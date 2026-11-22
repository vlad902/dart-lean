module

public import DartLean.Slop.Rings.R_87.Def
public import DartLean.Slop.Triangular.TriangularLoewy
public import DartLean.Slop.RingTheorems.T_544
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DartLean.Slop.Rings.R_87.Subsets
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Quaternion

namespace DartLean

/-- **DART's `cardinality = 𝔠` for `RING_000087`** — `|ℂ| · |ℍ| · |ℍ| = 𝔠`. -/
@[dart_ring_fact]
theorem R_87_card_eq : Cardinal.mk R_87 = Cardinal.continuum := by
  have h1 : Cardinal.mk ℍ[ℝ] = Cardinal.continuum := by
    rw [Cardinal.mk_quaternion_of_infinite ℝ, Cardinal.mk_real]
  have h2 : Cardinal.mk R_87N = Cardinal.continuum := h1
  change Cardinal.mk ((ℂ × ℍ[ℝ]) × R_87N) = _
  rw [Cardinal.mk_prod, Cardinal.mk_prod, h1, h2, Cardinal.mk_complex]
  simp only [Cardinal.lift_id]
  rw [Cardinal.continuum_mul_self, Cardinal.continuum_mul_self]

/-- `R_87` is uncountable. -/
theorem R_87_not_countable : ¬ Countable R_87 := fun h => by
  have hle := Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_87_card_eq] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000087 = [[ℂ, ℍ], [0, ℍ]]`:
**`0`** on both sides, deduced by *"Logic (rings) 544: has Krull dimension (classical) 0 <=== ring
is Artinian on the left or right"* — `T_544` fed by `P_63_left_R_87`.

Mathlib's `ringKrullDim` is commutative-only and `R_87` is not commutative, so this uses
`ringClassicalKrullDim`, the `Order.krullDim` of the poset of prime *two-sided* ideals. -/
@[dart_ring_fact]
theorem R_87_krullDim_eq : ringClassicalKrullDim R_87 = 0 :=
  T_544 (Or.inl P_63_left_R_87)

/-- The same on the right (`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_87_krullDim_op_eq : ringClassicalKrullDim R_87ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact R_87_krullDim_eq

/-! # `DIM_000002` (composition length) for `RING_000087`: `4` on the left, **`3` on the right**

Berberian's incompressible Baer ring is the triangular ring `R_87 = [[ℂ, ℍ], [0, ℍ]]`, and this
is one of only two places in DART's composition-length column where the two sides genuinely
differ.  `length_triangular` / `length_triangular_op` reduce both cells to lengths over the two
corners:

* **left** `ℓ(R_87) = ℓ_ℂ(ℍ) + ℓ(ℂ) + ℓ(ℍ) = 2 + 1 + 1 = 4` — the off-diagonal `ℍ` is *not*
  simple as a left `ℂ`-module, it is a `ℂ`-vector space of dimension `2` (the scalar tower
  `ℝ → ℂ → ℍ` of `R_87/P_63.lean`, `4 = 2 · 2`);
* **right** `ℓ(R_87ᵐᵒᵖ) = ℓ_{ℍᵐᵒᵖ}(ℍ) + ℓ(ℂᵐᵒᵖ) + ℓ(ℍᵐᵒᵖ) = 1 + 1 + 1 = 3` — as a *right*
  `ℍ`-module the off-diagonal entry is `ℍ` itself, hence simple (`isSimpleModule_op_self`).

This matches DART's recorded `left_dimension = 4`, `right_dimension = 3` for `DIM_000002` exactly
(side `2` ↦ left, side `3` ↦ right, unmirrored), and it is a direct confirmation of DART's
side-code convention on the one ring where the two values differ by an amount that could not be a
coincidence.
-/

/-- The off-diagonal entry of `RING_000087` is a **two**-dimensional left `ℂ`-module. -/
theorem R_87_finrank_bimod : Module.finrank ℂ R_87N = 2 := by
  have htower : Module.finrank ℝ ℂ * Module.finrank ℂ R_87N = Module.finrank ℝ R_87N :=
    Module.finrank_mul_finrank ℝ ℂ R_87N
  have h2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have h4 : Module.finrank ℝ R_87N = 4 :=
    show Module.finrank ℝ ℍ[ℝ] = 4 from Quaternion.finrank_eq_four
  rw [h2, h4] at htower
  omega

/-- `ℓ_ℂ(ℍ) = 2`. -/
theorem R_87_bimod_length : Module.length ℂ (TriBimod ℂ ℍ[ℝ] R_87N) = 2 := by
  have h : Module.length ℂ R_87N = Module.finrank ℂ R_87N := Module.length_eq_finrank ℂ R_87N
  rw [R_87_finrank_bimod] at h
  exact h

/-- `ℓ_{ℍᵐᵒᵖ}(ℍ) = 1`: the off-diagonal entry is simple as a right `ℍ`-module. -/
theorem R_87_bimod_length_op : Module.length ℍ[ℝ]ᵐᵒᵖ (TriBimod ℂ ℍ[ℝ] R_87N) = 1 :=
  have : IsSimpleModule ℍ[ℝ]ᵐᵒᵖ (TriBimod ℂ ℍ[ℝ] R_87N) := isSimpleModule_op_self ℍ[ℝ]
  Module.length_eq_one _ _

/-- DART's `DIM_000002` (composition length) for `RING_000087`, **left** value: `4`. -/
@[dart_ring_fact]
theorem R_87_length_eq : Module.length R_87 R_87 = 4 := by
  change Module.length (Triangular ℂ ℍ[ℝ] R_87N) (Triangular ℂ ℍ[ℝ] R_87N) = 4
  rw [length_triangular ℂ ℍ[ℝ] R_87N, R_87_bimod_length,
    length_self_eq_one_of_divisionRing ℂ, length_self_eq_one_of_divisionRing ℍ[ℝ]]
  rfl

/-- DART's `DIM_000002` (composition length) for `RING_000087`, **right** value: `3`. -/
@[dart_ring_fact]
theorem R_87_length_op_eq : Module.length R_87ᵐᵒᵖ R_87ᵐᵒᵖ = 3 := by
  change Module.length (Triangular ℂ ℍ[ℝ] R_87N)ᵐᵒᵖ (Triangular ℂ ℍ[ℝ] R_87N)ᵐᵒᵖ = 3
  rw [length_triangular_op ℂ ℍ[ℝ] R_87N, R_87_bimod_length_op,
    length_self_eq_one_of_divisionRing ℂᵐᵒᵖ, length_self_eq_one_of_divisionRing ℍ[ℝ]ᵐᵒᵖ]
  rfl

/-- **DART's `DIM_000007` for `RING_000087`**, left: Loewy length `2`. The radical is the
square-zero off-diagonal bimodule (`Triangular.loewyLengthLeft_eq_two_of_divisionRing`). -/
@[dart_ring_fact]
theorem R_87_loewyLength_eq : loewyLengthLeft R_87 = 2 :=
  Triangular.loewyLengthLeft_eq_two_of_divisionRing (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)

/-- **DART's `DIM_000007` for `RING_000087`**, right: Loewy length `2`. -/
@[dart_ring_fact]
theorem R_87_loewyLength_op_eq : loewyLengthLeft R_87ᵐᵒᵖ = 2 :=
  Triangular.loewyLengthRight_eq_two_of_divisionRing (A := ℂ) (B := ℍ[ℝ]) (N := R_87N)

/-! ### Uniform dimension

Both socles are maximal one-sided ideals (`R_87 / soc_L ≅ ℍ`, `R_87 / soc_R ≅ ℂ`), so
`udim = ℓ(soc) = ℓ(R) - 1`: `3` on the left, `2` on the right. -/

/-- The left socle `{b = 0}` is a maximal left ideal. -/
theorem R_87_isCoatom_socle : IsCoatom (Ring.socle R_87) := by
  have hmem : ∀ x : R_87, x ∈ Ring.socle R_87 ↔ x.fst.2 = 0 := fun x => by
    rw [← SetLike.mem_coe, R_87_socle_eq]; rfl
  refine ⟨fun h => ?_, fun L hL => ?_⟩
  · have : (1 : R_87) ∈ Ring.socle R_87 := h ▸ Submodule.mem_top
    rw [hmem, ← R_87.mk_one, R_87.fst_mk] at this
    exact one_ne_zero this
  · obtain ⟨y, hyL, hy⟩ := IsConcreteLE.exists_of_lt hL
    rw [hmem] at hy
    obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk y
    rw [R_87.fst_mk] at hy
    have hf : R_87.mk 0 1 0 ∈ L := by
      have := L.smul_mem (R_87.mk 0 b⁻¹ 0) hyL
      rw [smul_eq_mul, R_87.mk_mul_mk] at this
      simpa [inv_mul_cancel₀ (show b ≠ 0 from hy)] using this
    have he : R_87.mk 1 0 0 ∈ L := hL.le ((hmem _).mpr (by rw [R_87.fst_mk]))
    rw [Ideal.eq_top_iff_one]
    have := L.add_mem he hf
    rwa [show R_87.mk 1 0 0 + R_87.mk 0 1 0 = 1 by
      rw [← R_87.mk_one]; change Triangular.mk _ _ _ + Triangular.mk _ _ _ = _
      rw [Triangular.mk_add_mk, add_zero, zero_add,
        show (R_87N.of 0 + R_87N.of 0 : R_87N) = R_87N.of 0 from add_zero (0 : R_87N)]; rfl] at this

/-- The right socle `{a = 0}` is a maximal right ideal. -/
theorem R_87_isCoatom_socle_op : IsCoatom (Ring.socle R_87ᵐᵒᵖ) := by
  have hmem : ∀ x : R_87ᵐᵒᵖ, x ∈ Ring.socle R_87ᵐᵒᵖ ↔ x.unop.fst.1 = 0 := fun x => by
    rw [← SetLike.mem_coe, R_87_socle_op_eq]; rfl
  refine ⟨fun h => ?_, fun L hL => ?_⟩
  · have : (1 : R_87ᵐᵒᵖ) ∈ Ring.socle R_87ᵐᵒᵖ := h ▸ Submodule.mem_top
    rw [hmem, MulOpposite.unop_one, ← R_87.mk_one, R_87.fst_mk] at this
    exact one_ne_zero this
  · obtain ⟨y, hyL, hy⟩ := IsConcreteLE.exists_of_lt hL
    rw [hmem] at hy
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective y
    obtain ⟨a, b, n, rfl⟩ := R_87.exists_mk y
    rw [MulOpposite.unop_op, R_87.fst_mk] at hy
    have he : MulOpposite.op (R_87.mk 1 0 0) ∈ L := by
      have := L.smul_mem (MulOpposite.op (R_87.mk a⁻¹ 0 0)) hyL
      rw [smul_eq_mul, ← MulOpposite.op_mul, R_87.mk_mul_mk] at this
      simpa [mul_inv_cancel₀ (show a ≠ 0 from hy)] using this
    have hf : MulOpposite.op (R_87.mk 0 1 0) ∈ L :=
      hL.le ((hmem _).mpr (by rw [MulOpposite.unop_op, R_87.fst_mk]))
    rw [Ideal.eq_top_iff_one]
    have := L.add_mem he hf
    rwa [← MulOpposite.op_add, show R_87.mk 1 0 0 + R_87.mk 0 1 0 = 1 by
      rw [← R_87.mk_one]; change Triangular.mk _ _ _ + Triangular.mk _ _ _ = _
      rw [Triangular.mk_add_mk, add_zero, zero_add,
        show (R_87N.of 0 + R_87N.of 0 : R_87N) = R_87N.of 0 from add_zero (0 : R_87N)]; rfl,
      MulOpposite.op_one] at this

/-- **`DIM_000006` (left) for `RING_000087`: uniform dimension `3`** (`soc_L = ℂ ⊕ ℂ²`). -/
@[dart_ring_fact]
theorem R_87_udim_eq : udim R_87 R_87 = 3 := by
  have : IsArtinianRing R_87 := P_63_left_R_87
  exact udim_self_eq_of_isCoatom_socle (by rw [R_87_length_eq]; rfl) R_87_isCoatom_socle

/-- **`DIM_000006` (right) for `RING_000087`: uniform dimension `2`** (`soc_R = ℍ ⊕ ℍ`). -/
@[dart_ring_fact]
theorem R_87_udim_op_eq : udim R_87ᵐᵒᵖ R_87ᵐᵒᵖ = 2 := by
  have : IsArtinianRing R_87ᵐᵒᵖ := P_63_right_R_87
  exact udim_self_eq_of_isCoatom_socle (by rw [R_87_length_op_eq]; rfl) R_87_isCoatom_socle_op

end DartLean
