module

public import DartLean.Slop.Rings.R_46.Properties
public import DartLean.Slop.Rings.R_69.Properties
public import DartLean.Slop.Rings.R_46.Def
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_69.Dimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.GlobalDimPID
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

/-!
# Dimensions of `R_46 = [[F₂, F₂], [0, ℤ_(2)]]`

Uniform dimension, cardinality and related dimension facts.
-/

namespace DartLean

/-! ## Uniform dimension of `R_46 = [[F₂, F₂], [0, ℤ_(2)]]`

* **Left: `3`.**  `2ℤ_(2)` kills the off-diagonal `F₂` (it acts through the residue map), so the
  second column contains the independent left ideals `[[0, F₂], [0, 0]]` and `[[0, 0], [0, 2ℤ_(2)]]`;
  with the first column `[[F₂, 0], [0, 0]]` they form an essential direct sum of three uniform left
  ideals (`(0, b, n) ↦ (0, 2b, 0)` for `b ≠ 0`).
* **Right: `2`.**  `R_R = [[F₂, F₂], [0, 0]] ⊕ [[0, 0], [0, ℤ_(2)]]`; the first row is uniform since
  its off-diagonal part `F₂` is simple and `1 · 1 ≠ 0`, the second is the domain `ℤ_(2)`. -/

namespace R_46.Uniform

open MulOpposite

/-- `2ℤ_(2)`. -/
noncomputable def J : Submodule R_69 R_69 := Submodule.span R_69 {2}

theorem residueOp_op (b : R_69) : R_46residueOp (op b) = R_46residue b := rfl

theorem J_kill : ∀ b ∈ J, ∀ n : R_46N, (op b : R_69ᵐᵒᵖ) • n ∈ (⊥ : Submodule (ZMod 2) R_46N) := by
  intro b hb n
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [Submodule.mem_bot]
  change R_46residueOp (op (c • (2 : R_69))) * R_46N.val n = 0
  rw [residueOp_op, smul_eq_mul, map_mul, map_ofNat]
  simp only [mul_assoc]
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, mul_zero]

theorem isUniform_J : IsUniformSubmodule J :=
  (ProdUniform.isUniform_top_of_isDomain R_69).of_le le_top
    (by rw [J, Ne, Submodule.span_singleton_eq_bot]; exact R_69_two_ne_zero)

theorem isUniform_N_left : IsUniformSubmodule (⊤ : Submodule (ZMod 2) R_46N) :=
  UDC.isUniform_top_of_divisionRing (ZMod 2)

theorem isUniform_N_right : IsUniformSubmodule (⊤ : Submodule R_69ᵐᵒᵖ R_46N) := by
  refine UDC.isUniformSubmodule_of_forall top_ne_bot fun x _ y _ hx hy => ⟨1, 1, ?_, ?_⟩
  · have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    rw [one_smul, one_smul]
    exact (h1 x hx).trans (h1 y hy).symm
  · rwa [one_smul]

end R_46.Uniform

/-- DART's recorded cardinality `ℵ₀` for `RING_000046`. -/
@[dart_ring_fact]
theorem R_46_card_eq : Cardinal.mk R_46 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

/-- DART's `DIM_000002` (composition length) for `RING_000046` (Varadarajan's left-not-right
co-Hopfian ring): `∞`.  The Jacobson radical of `R_46` is not nil (`not_P_22_R_46`), whereas an
Artinian ring is semiprimary and so has a nilpotent — in particular nil — radical. -/
@[dart_ring_fact]
theorem R_46_length_eq : Module.length R_46 R_46 = ⊤ :=
  length_self_eq_top_of_not_P_22 not_P_22_R_46

/-- DART's `DIM_000002` (composition length) for `RING_000046`, **right** value: `∞`.
`P_22` (nil Jacobson radical) is symmetric, so the same refutation covers `R_46ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_46_length_op_eq : Module.length R_46ᵐᵒᵖ R_46ᵐᵒᵖ = ⊤ :=
  length_op_eq_top_of_not_P_22 not_P_22_R_46

/-- **DART's `DIM_000001` for `RING_000046`: `1`.**  `[[F₂, F₂], [0, ℤ_(2)]]` has the classical
Krull dimension of its diagonal `F₂ × ℤ_(2)`, i.e. `max 0 1`. -/
@[dart_ring_fact]
theorem R_46_krullDim_eq : ringClassicalKrullDim R_46 = 1 := by
  change ringClassicalKrullDim (Triangular (ZMod 2) R_69 R_46N) = 1
  rw [ringClassicalKrullDim_triangular_comm, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_69_krullDim_eq), ringKrullDim_eq_zero_of_field]
  norm_num

/-- **`l.gl.dim R_46 ≤ 2`**: `R_46 ↠ F₂ × ℤ_(2)` has hereditary target and kernel the
off-diagonal `F₂`, a projective left ideal (`F₂`-subspaces are free, acted on through the first
diagonal entry); `GlobalDimNonReduced.globalDimension_tsze_le_two`. -/
theorem R_46_globalDimension_le_two : globalDimension.{0} R_46 ≤ 2 := by
  have h2 : P_70.left (ZMod 2) := P_70_left_of_P_65_left ⟨inferInstance, inferInstance⟩
  have h69 : P_70.left R_69 := P_70_left_of_P_65_left P_65_left_R_69
  refine GlobalDimNonReduced.globalDimension_tsze_le_two (S := ZMod 2 × R_69)
    (M := TriBimod (ZMod 2) R_69 R_46N) (e := (1, 0)) (fun s m => ?_) (fun s m => ?_)
    (GlobalDimNonReduced.projective_submodule_prod_of_free (A := ZMod 2) (B := R_69)
      (fun p m => TriBimod.smul_def p m) (fun _ => inferInstance))
    (GlobalDimNonReduced.P_70_left_prod h2 h69)
  · rw [TriBimod.smul_def, TriBimod.smul_def]; simp
  · rw [TriBimod.op_smul_def]; simp

/-- **`DIM_000004` (left) for `RING_000046`: global dimension `2`.**  The upper bound is
`R_46_globalDimension_le_two`; `R_46` is not left Rickart (`not_P_72_left_R_46`), so it has a
non-projective left ideal. -/
@[dart_ring_fact]
theorem R_46_globalDimension_eq : globalDimension.{0} R_46 = 2 :=
  le_antisymm R_46_globalDimension_le_two
    (GlobalDimNonReduced.two_le_globalDimension_of_not_P_72_left not_P_72_left_R_46)

/-- **`DIM_000004` (right) for `RING_000046`: global dimension `2`** (Auslander: `R_46` is
Noetherian on both sides). -/
@[dart_ring_fact]
theorem R_46_globalDimension_op_eq : globalDimension.{0} R_46ᵐᵒᵖ = 2 := by
  have : IsNoetherianRing R_46 := P_64_left_R_46
  have : IsNoetherianRing R_46ᵐᵒᵖ := P_64_right_R_46
  rw [← globalDimension_eq_globalDimension_op, R_46_globalDimension_eq]

/-- **`DIM_000005` for `RING_000046`: weak global dimension `2`** (left Noetherian). -/
@[dart_ring_fact]
theorem R_46_weakGlobalDim_eq : weakGlobalDim R_46 = 2 := by
  have : IsNoetherianRing R_46 := P_64_left_R_46
  rw [← globalDimension_eq_weakGlobalDim, R_46_globalDimension_eq]

section
open R_46.Uniform in
/-- **DART's `DIM_000006` for `RING_000046`**, left: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_46_udim_eq : udim R_46 R_46 = 3 :=
  UDC.Tri.udim_eq_three_of_kill (A := ZMod 2) (B := R_69) (N := R_46N)
    (UDC.isUniform_top_of_divisionRing _) isUniform_N_left J_kill isUniform_J
    fun b hb => ⟨2, Submodule.mem_span_singleton.mpr ⟨b, by rw [smul_eq_mul, mul_comm]⟩,
      mul_ne_zero R_69_two_ne_zero hb⟩
end

section
open R_46.Uniform in
/-- **DART's `DIM_000006` for `RING_000046`**, right: uniform dimension `2`. -/
@[dart_ring_fact]
theorem R_46_udim_op_eq : udim R_46ᵐᵒᵖ R_46ᵐᵒᵖ = 2 :=
  UDC.Tri.udim_op_eq_two (A := ZMod 2) (B := R_69) (N := R_46N)
    (ProdUniform.isUniform_top_of_isDomain R_69ᵐᵒᵖ) isUniform_N_right
    fun a ha => ⟨R_46N.of 1, by
      change (a * 1 : ZMod 2) ≠ 0
      rwa [mul_one]⟩
end

end DartLean
