module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_97.Def
public import DartLean.Slop.Triangular.TriangularExtra

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000110`: `RING_000069` (ℤ_(2)) `IMAGE_OF` `RING_000097` (Puninski's triangular
serial ring `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`). The `(1,1)`-entry projection `fstRingHom` is
surjective. -/
@[dart_ring_rel]
theorem RR_110 : ImageOf R_69 R_97 :=
  ⟨Triangular.fstRingHom, Triangular.fstRingHom_surjective'⟩

end DartLean
