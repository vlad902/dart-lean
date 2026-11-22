module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_53.Def
public import DartLean.Rings.R_1.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000002`: `RING_000053` (`ℤ/(n)`, `n` divisible by two primes and a square)
`IMAGE_OF` `RING_000001` (`ℤ`), for every valid `n`. The map is the canonical cast
`ℤ → ℤ/(n)`, surjective for every modulus. -/
@[dart_ring_rel]
theorem RR_2 : ∀ prm : R_53.Param, ImageOf (R_53 prm) R_1 :=
  fun prm => ⟨Int.castRingHom (ZMod prm.n), ZMod.intCast_surjective⟩

end DartLean
