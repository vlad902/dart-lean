module

public import DartLean.Slop.Rings.R_206.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_206.P_72
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.GlobalDimPID
public import Mathlib.LinearAlgebra.FreeModule.PID
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_206.Uniform
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

namespace DartLean

/-- **`#R_206 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since `ℤ ↪ ℤ × ℤ ↪ R_206`. -/
@[dart_ring_fact]
theorem R_206_card_eq : Cardinal.mk R_206 = Cardinal.aleph0 := by
  have : Countable R_206 := P_149_R_206
  have : Infinite R_206 := Infinite.of_injective
      (fun z : ℤ => (TrivSqZeroExt.inl ((z, z) : ℤ × ℤ) : TrivSqZeroExt (ℤ × ℤ) R_206N))
      (TrivSqZeroExt.inl_injective.comp fun a b h => by simpa using h)
  exact Cardinal.mk_eq_aleph0 R_206

/-- **DART's `DIM_000001` for `RING_000206`: `1`.**  The Kronecker algebra
`[[ℤ, ℤ²], [0, ℤ]] = (ℤ × ℤ) ⋉ ℤ²` has the classical Krull dimension of `ℤ × ℤ`. -/
@[dart_ring_fact]
theorem R_206_krullDim_eq : ringClassicalKrullDim R_206 = 1 := by
  change ringClassicalKrullDim (TrivSqZeroExt (ℤ × ℤ) R_206N) = 1
  rw [ringClassicalKrullDim_trivSqZeroExt, ringClassicalKrullDim_eq_ringKrullDim,
    ringKrullDim_prod, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField, max_self]

/-- Every `ℤ`-submodule of the off-diagonal entry `ℤ²` is free. -/
theorem R_206N_free_submodule (P' : Submodule ℤ R_206N) : Module.Free ℤ P' := by
  let e : R_206N ≃ₗ[ℤ] ℤ × ℤ := (AddEquiv.refl (ℤ × ℤ) : R_206N ≃+ ℤ × ℤ).toIntLinearEquiv
  set Q := P'.map (e : R_206N →ₗ[ℤ] ℤ × ℤ)
  have : Module.Finite ℤ Q := Module.IsNoetherian.finite ℤ Q
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv (e.submoduleMap P').symm

/-- **`l.gl.dim R_206 ≤ 2`**: `R_206 ↠ ℤ × ℤ` has hereditary target and kernel `ℤ²`, whose left
ideals are free `ℤ`-modules acted on through the first diagonal entry
(`GlobalDimNonReduced.globalDimension_tsze_le_two`). -/
theorem R_206_globalDimension_le_two : globalDimension.{0} R_206 ≤ 2 := by
  have hZ : P_70.left ℤ := P_70_left_of_P_65_left ⟨inferInstance, inferInstance⟩
  refine GlobalDimNonReduced.globalDimension_tsze_le_two (S := ℤ × ℤ) (M := R_206N) (e := (1, 0))
    (fun s m => ?_) (fun s m => ?_)
    (GlobalDimNonReduced.projective_submodule_prod_of_free (A := ℤ) (B := ℤ)
      (fun p m => R_206.Bimodule.smul_def p m) R_206N_free_submodule)
    (GlobalDimNonReduced.P_70_left_prod hZ hZ)
  · rw [R_206.Bimodule.smul_def, R_206.Bimodule.smul_def]; simp
  · rw [R_206.Bimodule.op_smul_def]; simp

/-- **`DIM_000004` (left) for `RING_000206`: global dimension `2`.**  The upper bound is
`R_206_globalDimension_le_two`; `R_206` is not left Rickart (`not_P_72_left_R_206`), so it has a
non-projective left ideal. -/
@[dart_ring_fact]
theorem R_206_globalDimension_eq : globalDimension.{0} R_206 = 2 :=
  le_antisymm R_206_globalDimension_le_two
    (GlobalDimNonReduced.two_le_globalDimension_of_not_P_72_left not_P_72_left_R_206)

/-- **`DIM_000004` (right) for `RING_000206`: global dimension `2`** (Auslander: `R_206` is
Noetherian on both sides). -/
@[dart_ring_fact]
theorem R_206_globalDimension_op_eq : globalDimension.{0} R_206ᵐᵒᵖ = 2 := by
  have : IsNoetherianRing R_206 := P_64_left_R_206
  have : IsNoetherianRing R_206ᵐᵒᵖ := P_64_right_R_206
  rw [← globalDimension_eq_globalDimension_op, R_206_globalDimension_eq]

/-- **`DIM_000005` for `RING_000206`: weak global dimension `2`** (left Noetherian). -/
@[dart_ring_fact]
theorem R_206_weakGlobalDim_eq : weakGlobalDim R_206 = 2 := by
  have : IsNoetherianRing R_206 := P_64_left_R_206
  rw [← globalDimension_eq_weakGlobalDim, R_206_globalDimension_eq]

section
section
open R_206.Uniform MulOpposite
attribute [local instance] R_206.Uniform.opModule R_206.Uniform.opSMulComm
/-- **DART's `DIM_000006` for `RING_000206`**, left: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_206_udim_eq : udim R_206 R_206 = 3 := by
  rw [udim_ringEquiv toTri]
  exact UDC.Tri.udim_eq_succ (A := ℤ) (B := ℤ) (N := R_206N)
    (ProdUniform.isUniform_top_of_isDomain ℤ)
    (isUniformSum_top (fun c => ⟨c, fun _ => rfl⟩) (fun z => ⟨z, fun _ => rfl⟩))
    fun b hb => ⟨R_206N.of (1, 0), fun h => hb (by
      have := congrArg (fun u => (R_206N.val u).1) h
      simpa [op_smul_def, zsmul_val] using this)⟩
end
end

section
section
open R_206.Uniform MulOpposite
attribute [local instance] R_206.Uniform.opModule R_206.Uniform.opSMulComm
/-- **DART's `DIM_000006` for `RING_000206`**, right: uniform dimension `3`. -/
@[dart_ring_fact]
theorem R_206_udim_op_eq : udim R_206ᵐᵒᵖ R_206ᵐᵒᵖ = 3 := by
  rw [udim_ringEquiv (RingEquiv.op toTri)]
  exact UDC.Tri.udim_op_eq_succ (A := ℤ) (B := ℤ) (N := R_206N)
    (ProdUniform.isUniform_top_of_isDomain ℤᵐᵒᵖ)
    (isUniformSum_top (fun c => ⟨c.unop, fun _ => rfl⟩) (fun z => ⟨op z, fun _ => rfl⟩))
    fun a ha => ⟨R_206N.of (1, 0), fun h => ha (by
      have := congrArg (fun u => (R_206N.val u).1) h
      simpa [zsmul_val] using this)⟩
end
end

end DartLean
