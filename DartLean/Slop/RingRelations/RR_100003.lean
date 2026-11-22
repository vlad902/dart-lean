module

public import DartLean.Slop.Rings.R_213.Basic
public import DartLean.Slop.Framework.RingRelation

@[expose] public section

universe u

namespace DartLean

/-- `RING_000212` `IMAGE_OF` `RING_000213`, for every parameter: the constant coefficient
(`R_213.constantCoeff_surjective`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100003 : ∀ prm : R_212.Param.{u}, ImageOf (R_212 prm) (R_213 prm) :=
  fun prm => ⟨PowerSeries.constantCoeff, R_213.constantCoeff_surjective prm⟩

end DartLean
