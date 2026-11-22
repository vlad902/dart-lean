module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_52.Def
public import DartLean.Slop.Rings.R_57.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000026`: `RING_000052` (the countably infinite Boolean ring) `SUBRING_OF`
`RING_000057` (`∏_{i=1}^∞ 𝔽₂`). `R_52` is literally the subring `evConstSubring₂` of
`ℕ → 𝔽₂ = R_57`, so its inclusion is the witness. -/
@[dart_ring_rel]
theorem RR_26 : SubringOf R_52 R_57 :=
  ⟨evConstSubring₂.subtype, evConstSubring₂.subtype_injective⟩

end DartLean
