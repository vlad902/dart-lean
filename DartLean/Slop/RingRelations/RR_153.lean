module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.PiFactorwise
public import DartLean.Slop.Rings.R_57.Def
public import DartLean.Slop.Rings.R_179.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000153`: `RING_000057` (`∏_{i=1}^∞ 𝔽_2`) `IMAGE_OF` `RING_000179`
(`∏_{i=1}^∞ ℤ/(2^i)`), via the reduction-mod-`2` maps `ZMod (2^(i+1)) →+* ZMod 2`, applied
factorwise; each is surjective (`ZMod.castHom_surjective`). -/
@[dart_ring_rel]
theorem RR_153 : ImageOf R_57 R_179 :=
  ⟨RingHom.piFactorwise fun i : ℕ =>
      ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero i)) (ZMod 2),
    RingHom.piFactorwise_surjective _ fun i =>
      ZMod.castHom_surjective (dvd_pow_self 2 (Nat.succ_ne_zero i))⟩

end DartLean
