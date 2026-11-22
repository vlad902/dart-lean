module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_126.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000099`: `RING_000066` (the first Weyl algebra) `IMAGE_OF` `RING_000126`
(`TrivSqZeroExt (ℤ × A₁) N`), for every parameter. Project to `ℤ × A₁`, then to `A₁`. -/
@[dart_ring_rel]
theorem RR_99 : ∀ prm : R_126.Param, ImageOf R_66 (R_126 prm) := fun prm =>
  ⟨(RingHom.snd ℤ R_66).comp (TrivSqZeroExt.fstHom ℤ (ℤ × R_66) (R_126N prm)).toRingHom,
    fun a => ⟨TrivSqZeroExt.inl (0, a), rfl⟩⟩

end DartLean
