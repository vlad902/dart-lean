module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.ZsqrtdComplex
public import DartLean.Slop.Rings.R_4.Def
public import DartLean.Slop.Rings.R_77.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000004`: `RING_000077` (ℤ[√-5]) `SUBRING_OF` `RING_000004` (ℂ). -/
@[dart_ring_rel]
theorem RR_4 : SubringOf R_77 R_4 :=
  ⟨zsqrtdNegFiveToComplex, zsqrtdNegFiveToComplex_injective⟩

end DartLean
