module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.ZsqrtdComplex
public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Rings.R_77.Def

@[expose] public section

namespace DartLean

namespace RR_41

/-- The embedding `ℤ[√-5] ↪ ℂ` lands in the algebraic integers, since `ℤ[√-5]` is integral
over `ℤ` and `map_isIntegral_int` transports integrality along any ring homomorphism. -/
noncomputable def emb : R_77 →+* R_33 :=
  RingHom.codRestrict zsqrtdNegFiveToComplex (integralClosure ℤ ℂ)
    (fun a => (mem_integralClosure_iff ℤ ℂ).mpr
      (map_isIntegral_int zsqrtdNegFiveToComplex (Algebra.IsIntegral.isIntegral a)))

theorem emb_injective : Function.Injective emb :=
  fun _ _ h => zsqrtdNegFiveToComplex_injective (congrArg Subtype.val h)

end RR_41

/-- `RINGRELATION_000041`: `RING_000077` (ℤ[√-5]) `SUBRING_OF` `RING_000033` (algebraic integers). -/
@[dart_ring_rel]
theorem RR_41 : SubringOf R_77 R_33 := ⟨RR_41.emb, RR_41.emb_injective⟩

end DartLean
