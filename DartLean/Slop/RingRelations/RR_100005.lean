module

public import DartLean.Slop.Products.EvConstTail
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_48

@[expose] public section

namespace DartLean

/-- `RING_000069` (`ℤ_(2)`) `IMAGE_OF` `RING_000095` (`R(ℚ, ℤ_(2))`), via the tail map. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100005 : ImageOf R_69 R_95 :=
  ImageOf.congr (EvConst.imageOf S_95)
    (RingEquiv.ofBijective R_69toRat.rangeRestrict
      ⟨fun _ _ h => R_69toRat_injective (congrArg Subtype.val h),
        R_69toRat.rangeRestrict_surjective⟩).symm
    (RingEquiv.refl R_95)

end DartLean
