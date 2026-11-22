module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Rings.R_128.Dimension
public import Mathlib.RingTheory.Noetherian.OfPrime

@[expose] public section

namespace DartLean

/-- **`PROP_000064` (Noetherian) holds for `RING_000128`** — DaRT's recorded verdict, and the
whole point of Akizuki's example: `C_M` is a *Noetherian* local domain whose integral closure is
not a finite module.  DaRT's citation is Reid's Theorem (iii), *"`C_M` is a 1-dimensional
Noetherian local ring"* (Miles Reid, *Akizuki's counterexample*, arXiv:alg-geom/9503017).

Proof: by Reid's Main Claim every nonzero prime is the maximal ideal
(`R_128.eq_maximalIdeal_of_isPrime`), which is `(2, 2(z₀ − 1))` (`R_128.maximalIdeal_eq_span`),
hence finitely generated; conclude by Cohen's theorem (`IsNoetherianRing.of_prime_ne_bot`). -/
@[dart_ring_property]
theorem P_64_left_R_128 (prm : R_128.Param) : P_64.left (R_128 prm) := by
  change IsNoetherianRing (R_128 prm)
  refine IsNoetherianRing.of_prime_ne_bot fun P hP hne => ?_
  rw [R_128.eq_maximalIdeal_of_isPrime prm hP hne, R_128.maximalIdeal_eq_span]
  exact Submodule.fg_span (Set.toFinite _)

end DartLean
