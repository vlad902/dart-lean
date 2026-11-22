module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Rings.R_76.Def

@[expose] public section

namespace DartLean

namespace RR_35

/-- `ℤ[i]` is module-finite (hence integral) over `ℤ` (`Zsqrtd.instModuleFinite`). -/
instance : Algebra.IsIntegral ℤ GaussianInt := Algebra.IsIntegral.of_finite ℤ GaussianInt

/-- The embedding `ℤ[i] ↪ ℂ` (`GaussianInt.toComplex`) lands in the algebraic integers. -/
noncomputable def emb : R_76 →+* R_33 :=
  RingHom.codRestrict GaussianInt.toComplex (integralClosure ℤ ℂ)
    (fun a => (mem_integralClosure_iff ℤ ℂ).mpr
      (map_isIntegral_int GaussianInt.toComplex (Algebra.IsIntegral.isIntegral a)))

theorem emb_injective : Function.Injective emb :=
  fun _ _ h => GaussianInt.toComplex_injective (congrArg Subtype.val h)

end RR_35

/-- `RINGRELATION_000035`: `RING_000076` (ℤ[i]) `SUBRING_OF` `RING_000033` (algebraic integers). -/
@[dart_ring_rel]
theorem RR_35 : SubringOf R_76 R_33 := ⟨RR_35.emb, RR_35.emb_injective⟩

end DartLean
