module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_168.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000213`: `RING_000001` (`ℤ`) `IMAGE_OF` `RING_000168` (eventually constant
sequences in `ℤ`), via coordinate evaluation at `0` (`EvConst.eval`, already proved surjective for
an arbitrary subring in `DartLean/Slop/Products/EventuallyConstSubring.lean`). -/
@[dart_ring_rel]
theorem RR_213 : ImageOf R_1 R_168 :=
  ⟨EvConst.eval (⊤ : Subring ℤ) 0, EvConst.eval_surjective (⊤ : Subring ℤ) 0⟩

end DartLean
