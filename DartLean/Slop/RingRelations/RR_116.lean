module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.ZsqrtdImageOfInt
public import DartLean.Slop.Rings.R_76.Def
public import DartLean.Rings.R_6.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000116`: `RING_000076` (`ℤ[i]`, the Gaussian integers) `IMAGE_OF` `RING_000006`
(`ℤ[x]`). `X ↦ i`; `GaussianInt := Zsqrtd (-1)`. -/
@[dart_ring_rel]
theorem RR_116 : ImageOf R_76 R_6 :=
  ⟨zsqrtdOfInt (-1), zsqrtdOfInt_surjective (-1)⟩

end DartLean
