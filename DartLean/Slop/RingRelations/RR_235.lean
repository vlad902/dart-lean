module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_223.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000235`: `RING_000222` `SUBRING_OF` `RING_000223` (`R_222⟦X⟧`), via the
constants `PowerSeries.C`. -/
@[dart_ring_rel]
theorem RR_235 : SubringOf R_222 R_223 :=
  ⟨PowerSeries.C, fun a b h => by
    have := congrArg (PowerSeries.coeff (R := R_222) 0) h
    exact (PowerSeries.coeff_zero_C a).symm.trans (this.trans (PowerSeries.coeff_zero_C b))⟩

end DartLean
