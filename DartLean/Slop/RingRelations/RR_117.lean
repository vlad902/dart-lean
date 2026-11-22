module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_32.Def
public import DartLean.Rings.R_6.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000117`: `RING_000032` (`ℤ[x]/(x²-1)`) `IMAGE_OF` `RING_000006` (`ℤ[x]`). The
quotient map is the residue map onto `R_32 := Polynomial ℤ ⧸ R_32_ideal`. -/
@[dart_ring_rel]
theorem RR_117 : ImageOf R_32 R_6 :=
  ⟨Ideal.Quotient.mk R_32_ideal, Ideal.Quotient.mk_surjective⟩

end DartLean
