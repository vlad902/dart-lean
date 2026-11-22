module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_95.Def
public import DartLean.Slop.Rings.R_177.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000143`: `RING_000095` (reduced exchange ring which is not semiregular)
`SUBRING_OF` `RING_000177` (`∏_{i=0}^∞ ℚ`). `R_95` is literally the subring `EvConst S_95` of
`ℕ → ℚ = R_177`, so its inclusion is the witness. -/
@[dart_ring_rel]
theorem RR_143 : SubringOf R_95 R_177 :=
  ⟨(EvConst S_95).subtype, (EvConst S_95).subtype_injective⟩

end DartLean
