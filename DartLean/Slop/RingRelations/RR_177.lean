module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.FreeAlgebraSurjective
public import DartLean.Slop.Rings.R_165.Def
public import DartLean.Slop.Rings.R_196.Def

@[expose] public section

namespace DartLean

namespace RR_177Aux

/-- The first-coordinate projection `F ⋉ M → F` of the trivial extension `R_196 prm`. -/
noncomputable def fst (prm : R_196.Param.{u}) : R_196 prm →+* FreeField.R196.A8 where
  toFun := TrivSqZeroExt.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

theorem fst_surjective (prm : R_196.Param.{u}) : Function.Surjective (fst prm) :=
  fun a => ⟨TrivSqZeroExt.inl a, rfl⟩

/-- A surjection of generator sets `Fin 8 → Fin 2`. -/
def g : Fin 8 → Fin 2 := fun i => if i = 0 then 0 else 1

theorem g_surjective : Function.Surjective g := by decide

end RR_177Aux

/-- `RINGRELATION_000177`: `RING_000165` (`ℚ⟨x,y⟩`) `IMAGE_OF` `RING_000196` (the base ring
`F ⋉ D/(V ⊔ V)` for `RING_000197`), for every parameter `prm` (the division ring `D`). Project
onto `F = FreeField.R196.A8 = ℚ⟨8 generators⟩`, then collapse the eight generators onto two. -/
@[dart_ring_rel]
theorem RR_177 : ∀ prm : R_196.Param.{u}, ImageOf R_165 (R_196 prm) := fun prm =>
  ⟨(FreeAlgebra.lift ℚ (FreeAlgebra.ι ℚ ∘ RR_177Aux.g) : FreeField.R196.A8 →+* FreeAlgebra ℚ (Fin 2)).comp
      (RR_177Aux.fst prm),
    (RingRelations.freeAlgebra_lift_ι_comp_surjective RR_177Aux.g_surjective).comp
      (RR_177Aux.fst_surjective prm)⟩

end DartLean
