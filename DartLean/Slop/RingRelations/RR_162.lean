module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_64.Def
public import DartLean.Slop.Rings.R_184.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000162`: `RING_000064` (`ℚ[[x², x³]]`) `SUBRING_OF` `RING_000184` (`ℚ[[X]]`).
`R_64` is literally a `Subalgebra ℚ (PowerSeries ℚ)`; the embedding is `algebraMap R_64 (PowerSeries ℚ)`. -/
@[dart_ring_rel]
theorem RR_162 : SubringOf R_64 R_184 :=
  ⟨algebraMap R_64 (PowerSeries ℚ), R_64_algebraMap_injective⟩

end DartLean
