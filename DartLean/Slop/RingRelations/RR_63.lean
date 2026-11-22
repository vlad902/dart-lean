module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_66.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000063`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000066` (the first Weyl
algebra). The map `R_66.Ymap = aeval y : ℚ[X] → R_66` is injective (`R_66.Ymap_injective`). -/
@[dart_ring_rel]
theorem RR_63 : SubringOf R_7 R_66 :=
  ⟨(R_66.Ymap : Polynomial ℚ →+* R_66), R_66.Ymap_injective⟩

end DartLean
