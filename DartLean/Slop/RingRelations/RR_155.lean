module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.QuaternionMap
public import DartLean.Slop.Rings.R_180.Def
public import DartLean.Slop.Rings.R_5.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000155`: `RING_000180` (rational quaternions) `SUBRING_OF` `RING_000005` (ℍ).
Push every coordinate forward along `Rat.castHom ℝ`. -/
@[dart_ring_rel]
theorem RR_155 : SubringOf R_180 R_5 :=
  ⟨Quaternion.mapRingHom (Rat.castHom ℝ),
    Quaternion.mapRingHom_injective (Rat.castHom ℝ) (RingHom.injective _)⟩

end DartLean
