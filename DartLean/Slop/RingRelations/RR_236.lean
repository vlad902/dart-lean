module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_223.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000236`: `RING_000222` `IMAGE_OF` `RING_000223` (`R_222⟦X⟧`), via the constant
coefficient (evaluation at `X = 0`). -/
@[dart_ring_rel]
theorem RR_236 : ImageOf R_222 R_223 :=
  ⟨PowerSeries.constantCoeff, fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩⟩

end DartLean
