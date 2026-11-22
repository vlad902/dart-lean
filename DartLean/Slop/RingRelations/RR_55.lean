module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_106.Def
public import DartLean.Slop.Rings.R_109.Def

@[expose] public section

namespace DartLean

universe u

namespace RR_55Aux

/-- `𝔽̄₂` (the `ULift`ed algebraic closure used by `R_109`) as a `ZMod 2`-algebra. -/
noncomputable local instance algZMod2 : Algebra (ZMod 2) CozzensField.{u} :=
  ((algebraMap (ULift.{u} (ZMod 2)) CozzensField.{u}).comp
    (ULift.ringEquiv : ULift.{u} (ZMod 2) ≃+* ZMod 2).symm.toRingHom).toAlgebra

/-- An embedding of `AlgebraicClosure (ZMod 2)` into `CozzensField`, both being algebraic
closures of `𝔽₂`. -/
noncomputable def ι : R_106 →+* CozzensField.{u} :=
  (IsAlgClosed.lift (R := ZMod 2) (S := AlgebraicClosure (ZMod 2))
    (M := CozzensField.{u}) : AlgebraicClosure (ZMod 2) →+* CozzensField.{u})

/-- `R_106 → 𝔽̄₂ → 𝔽̄₂[t, t⁻¹; ρ]`, as constants. -/
noncomputable def embed : R_106 →+* R_109.{u} :=
  (SkewMonoidAlgebra.singleOneRingHom : CozzensField.{u} →+* SkewLaurent CozzensField.{u}).comp ι

theorem embed_injective : Function.Injective embed.{u} := fun a b h => by
  have h' := congrArg (fun f : SkewLaurent CozzensField.{u} => SkewLaurent.cf f 0) h
  change SkewLaurent.cf (SkewLaurent.Cc (ι a)) 0 = SkewLaurent.cf (SkewLaurent.Cc (ι b)) 0 at h'
  simp only [SkewLaurent.cf_Cc, ite_true] at h'
  exact ι.injective h'

end RR_55Aux

/-- `RINGRELATION_000055`: `RING_000106` (the algebraic closure of `𝔽₂`) `SUBRING_OF`
`RING_000109` (Cozzens' simple V-domain `𝔽̄₂[t, t⁻¹; Frobenius]`), as the constants. The two
Lean models of `𝔽̄₂` are identified by `IsAlgClosed.lift` (a field hom, hence injective). -/
@[dart_ring_rel]
theorem RR_55 : SubringOf R_106 R_109.{u} := ⟨RR_55Aux.embed, RR_55Aux.embed_injective⟩

end DartLean
