module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Rings.R_224.Def

@[expose] public section

/-! # `RINGRELATION_000661`: rational sequences embed in the restricted product -/

namespace DartLean

@[dart_ring_rel]
theorem RR_661 : SubringOf R_177 R_224 := by
  let f : ℚ →+* R_125 := R_125.ι.comp (algebraMap ℚ R_66)
  let g : ℚ →+* R_125.Frac := R_125.toFrac.comp f
  let ρ : R_177 →+* R_224 :=
    { toFun := fun x => RestrictedProduct.mk (fun i => g (x i))
        (.of_forall fun i => ⟨f (x i), rfl⟩)
      map_one' := R_224.ext fun _ => map_one g
      map_zero' := R_224.ext fun _ => map_zero g
      map_add' x y := R_224.ext fun i => map_add g (x i) (y i)
      map_mul' x y := R_224.ext fun i => map_mul g (x i) (y i) }
  refine ⟨ρ, fun x y h => ?_⟩
  funext i
  exact g.injective (congrArg (fun z => R_224.eval i z) h)

end DartLean
