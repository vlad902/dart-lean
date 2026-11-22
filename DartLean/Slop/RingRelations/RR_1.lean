module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_101.Def

@[expose] public section

namespace DartLean

open Polynomial

/-- `RINGRELATION_000001`: `RING_000006` (ℤ[x]) `SUBRING_OF` `RING_000101` (ℚ(x)). `ℤ[X] → ℚ[X]`
(coefficient-wise, injective since `Int.cast : ℤ → ℚ` is) followed by `ℚ[X] → ℚ(X)` (injective,
the structure map of a fraction field). -/
@[dart_ring_rel]
theorem RR_1 : SubringOf R_6 R_101 :=
  ⟨(algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)),
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.map_injective _ Int.cast_injective)⟩

end DartLean
