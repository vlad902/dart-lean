module

public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.Slop.Matrix.MatrixFirIdempotents

@[expose] public section

/-! # `R_197 = M₂(R_196)` modulo its square-zero kernel

`π = fst.mapMatrix : M₂(R_196) ↠ M₂(A8)` is surjective (`inl` splits it) and its kernel
`M₂(0 ⋉ M)` squares to zero, so it lies in the Jacobson radical. Over `A8 ≅ FA ℚ (Fin 8)`, a
fir, every nonzero idempotent of `M₂(A8)` is full and `M₂(A8)` is IC
(`DartLean/Slop/Matrix/MatrixFirIdempotents.lean`). -/

namespace DartLean

universe u

open FreeField R196 R_196 TrivSqZeroExt MatrixFirIdempotents

namespace R_197

/-- The projection `R_196 → A8` as a ring hom. -/
noncomputable def fstHom (prm : R_196.Param.{u}) : R_196 prm →+* A8 where
  toFun x := TrivSqZeroExt.fst (R := A8) (M := M prm) x
  map_one' := fst_one
  map_mul' x y := fst_mul x y
  map_zero' := fst_zero
  map_add' x y := fst_add x y

theorem fstHom_inl {prm : R_196.Param.{u}} (a : A8) :
    fstHom prm (inl (M := M prm) a) = a := rfl

/-- `π : M₂(R_196) → M₂(A8)`. -/
noncomputable abbrev piMat (prm : R_196.Param.{u}) :
    Matrix (Fin 2) (Fin 2) (R_196 prm) →+* Matrix (Fin 2) (Fin 2) A8 :=
  (fstHom prm).mapMatrix

/-- The `inl` lift of a matrix over `A8`. -/
noncomputable def lift (prm : R_196.Param.{u}) (a : Matrix (Fin 2) (Fin 2) A8) :
    Matrix (Fin 2) (Fin 2) (R_196 prm) :=
  a.map fun x => (inl (M := M prm) x : R_196 prm)

theorem piMat_lift {prm : R_196.Param.{u}} (a : Matrix (Fin 2) (Fin 2) A8) :
    piMat prm (lift prm a) = a :=
  Matrix.ext fun _ _ => rfl

theorem piMat_surjective (prm : R_196.Param.{u}) : Function.Surjective (piMat prm) :=
  fun a => ⟨lift prm a, piMat_lift a⟩

/-- The kernel of `π` multiplies to zero. -/
theorem mul_eq_zero_of_piMat {prm : R_196.Param.{u}} {x y : Matrix (Fin 2) (Fin 2) (R_196 prm)}
    (hx : piMat prm x = 0) (hy : piMat prm y = 0) : x * y = 0 := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact mul_eq_zero_of_fst (prm := prm) (congrFun (congrFun hx i) j)
    (congrFun (congrFun hy j) k)

/-- The kernel of `π` lies in the Jacobson radical. -/
theorem mem_jacobson_of_piMat {prm : R_196.Param.{u}} {x : Matrix (Fin 2) (Fin 2) (R_196 prm)}
    (hx : piMat prm x = 0) : x ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (R_196 prm)) := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun r => ?_
  have hn : piMat prm (r * x) = 0 := by rw [map_mul, hx, mul_zero]
  have hnn := mul_eq_zero_of_piMat hn hn
  refine ⟨⟨1 + r * x, 1 - r * x, ?_, ?_⟩, rfl⟩
  · rw [show (1 + r * x) * (1 - r * x) = 1 - r * x * (r * x) by noncomm_ring, hnn, sub_zero]
  · rw [show (1 - r * x) * (1 + r * x) = 1 - r * x * (r * x) by noncomm_ring, hnn, sub_zero]

/-- The word-coefficient isomorphism on `2 × 2` matrices. -/
noncomputable abbrev eMat : Matrix (Fin 2) (Fin 2) A8 ≃+* Matrix (Fin 2) (Fin 2) (FA ℚ (Fin 8)) :=
  (eA : A8 ≃ₐ[ℚ] FA ℚ (Fin 8)).toRingEquiv.mapMatrix

/-- Every nonzero idempotent of `M₂(A8)` is full. -/
theorem exists_sum_eq_one_A8 {e : Matrix (Fin 2) (Fin 2) A8} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) : ∃ a b : Fin 2 → Matrix (Fin 2) (Fin 2) A8, ∑ j, a j * e * b j = 1 := by
  obtain ⟨a, b, hab⟩ := exists_sum_eq_one_matrix_two fa_hfree (he.map eMat)
    ((map_ne_zero_iff _ eMat.injective).mpr he0)
  refine ⟨fun j => eMat.symm (a j), fun j => eMat.symm (b j), eMat.injective ?_⟩
  simp only [map_sum, map_mul, RingEquiv.apply_symm_apply, map_one]
  exact hab

/-- `M₂(A8)` is IC. -/
theorem ic_A8 : P158.IC (Matrix (Fin 2) (Fin 2) A8) := by
  have : InvariantBasisNumber (FA ℚ (Fin 8)) := FA.invariantBasisNumber_fa
  exact DartLean.P158.ic_map' eMat.symm (ic_matrix_two_of_free fa_hfree)

end R_197

end DartLean
