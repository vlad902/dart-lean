module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.ZsqrtdImageOfInt
public import DartLean.Slop.Rings.R_77.Def
public import DartLean.Rings.R_6.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000115`: `RING_000077` (`ℤ[√-5]`) `IMAGE_OF` `RING_000006` (`ℤ[x]`).
`X ↦ √-5`. -/
@[dart_ring_rel]
theorem RR_115 : ImageOf R_77 R_6 :=
  ⟨zsqrtdOfInt (-5), zsqrtdOfInt_surjective (-5)⟩

end DartLean
