module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_97.Def
public import DartLean.Slop.Triangular.TriangularKasch
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000109`: `RING_000084` (ℤ_2) `IMAGE_OF` `RING_000097` (Puninski's triangular
serial ring `[[ℤ_(2), ℤ_{2^∞}], [0, ℤ_2]]`). The `(2,2)`-entry projection `sndRingHom` is
surjective. -/
@[dart_ring_rel]
theorem RR_109 : ImageOf R_84 R_97 :=
  ⟨Triangular.sndRingHom (A := R_69) (B := ℤ_[2]) (N := Zpinf),
    Triangular.sndRingHom_surjective (A := R_69) (B := ℤ_[2]) (N := Zpinf)⟩

end DartLean
