module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_224.Properties

@[expose] public section

/-! # `RINGRELATION_000660`: the second Weyl algebra embeds as constant sequences -/

namespace DartLean

@[dart_ring_rel]
theorem RR_660 : SubringOf R_125 R_224 :=
  ⟨R_224.const, fun _ _ h => R_125.toFrac_injective (congrArg (R_224.eval 0) h)⟩

end DartLean
