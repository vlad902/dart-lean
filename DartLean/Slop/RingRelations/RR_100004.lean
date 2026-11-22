module

public import DartLean.Slop.Products.EvConstTail
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_96.Def

@[expose] public section

namespace DartLean

/-- `RING_000001` (`ℤ`) `IMAGE_OF` `RING_000096` (`R(ℚ, ℤ)`), via the tail map. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100004 : ImageOf R_1 R_96 :=
  ImageOf.congr (EvConst.imageOf S_96)
    ((RingEquiv.ofBijective (Int.castRingHom ℚ).rangeRestrict
      ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h),
        (Int.castRingHom ℚ).rangeRestrict_surjective⟩).symm : S_96 ≃+* R_1)
    (RingEquiv.refl R_96)

end DartLean
