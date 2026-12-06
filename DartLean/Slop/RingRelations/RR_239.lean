module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_222.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000239`: `RING_000222` (`ℚ·1 + I`) `SUBRING_OF` `RING_000176` (`T_ω(ℚ)`), via
the inclusion `R_222Sub ≤ R_176Sub`. -/
@[dart_ring_rel]
theorem RR_239 : SubringOf R_222 R_176 := ⟨R_222.toR_176, R_222.toR_176_injective⟩

end DartLean
