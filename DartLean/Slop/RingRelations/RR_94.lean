module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Slop.Rings.R_105.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000094`: `RING_000084` (ℤ_2) `IMAGE_OF` `RING_000105` (Ẑ, the profinite
completion of `ℤ`, realized as `∀ p : Nat.Primes, PadicInt p`). Evaluation at the prime `2` is a
surjective ring homomorphism (`Pi.evalRingHom`'s `RingHomSurjective` instance). -/
@[dart_ring_rel]
theorem RR_94 : ImageOf R_84 R_105 :=
  ⟨Pi.evalRingHom (fun p : Nat.Primes => PadicInt (p : ℕ)) ⟨2, Nat.prime_two⟩,
    Function.surjective_eval _⟩

end DartLean
