module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_5.Def
public import DartLean.Slop.Rings.R_198.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000184`: `RING_000005` (`ℍ`) `SUBRING_OF` `RING_000198` (`ℍ[x]`).
The constants embed via `Polynomial.C`. -/
@[dart_ring_rel]
theorem RR_184 : SubringOf R_5 R_198 :=
  ⟨Polynomial.C, Polynomial.C_injective⟩

end DartLean
