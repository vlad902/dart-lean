module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_122.Def
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000106`: `RING_000084` (ℤ_2) `IMAGE_OF` `RING_000122` (Pseudo-Frobenius, not
quasi-Frobenius ring, `T(ℤ_2, ℚ_2/ℤ_2)`). The first-coordinate projection `fstHom` is surjective. -/
@[dart_ring_rel]
theorem RR_106 : ImageOf R_84 R_122 :=
  ⟨(TrivSqZeroExt.fstHom ℤ_[2] ℤ_[2] Zpinf).toRingHom, TrivSqZeroExt.fst_surjective⟩

end DartLean
