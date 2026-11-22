module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_58.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000112`: `RING_000058` (simple, non-Artinian, von Neumann regular ring)
`IMAGE_OF` `RING_000015` (the full linear ring of a countable-dimensional right vector space).
`R_58` is *defined* as the quotient `R_15 ⧸ R_58S` (as a `RingCon`-quotient), so the quotient map
`R_58.mk` is the witness. -/
@[dart_ring_rel]
theorem RR_112 : ImageOf R_58 R_15 :=
  ⟨R_58.mk, R_58.mk_surjective⟩

end DartLean
