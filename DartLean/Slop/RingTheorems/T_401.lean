module

public import DartLean.RingProperties.P_151.Def
public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Radicals.Periodic

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000401`: "ring is periodic ===> ring is commutative".

This is **Jacobson's commutativity theorem**: if for every `x : R` there is an `n(x) > 1` with
`x ^ n(x) = x`, then `R` is commutative (Jacobson 1945). It is genuine mathematical content, not
a consequence of how the two properties are encoded here — `P_151` is the bare statement
`∀ x, ∃ n, 1 < n ∧ x ^ n = x` and `P_1` is `IsMulCommutative R`, with nothing shared between them.
Note that the exponent is allowed to depend on `x`, so this is *not* the uniform-exponent
statement that `BooleanRing.toCommRing` covers for `n = 2`.

The proof is in `DartLean/Slop/Radicals/Periodic.lean` as `mul_comm_of_isPeriodicRing`, following
S. W. Dolan, *A proof of Jacobson's theorem*, Canad. Math. Bull. **19** (1976), 59–61 — the
choice-free proof that `Mathlib/RingTheory/LittleWedderburn.lean` lists as future work. Its four
steps are `IsPeriodicRing.exists_hat` (`a ^ (n(a) - 1)` is a central idempotent),
`Periodic.lemma1` (the finite-field operator argument), and the two non-unit-counting descents
`Periodic.lemma3_absurd` and `Periodic.lemma4_absurd`, which end at finite division rings where
`littleWedderburn` applies. -/
@[dart_ring_theorem]
theorem T_401 : P_151 R → P_1 R := by
  dsimp [P_151, P_1]
  intro h
  exact isMulCommutative_iff.2 (mul_comm_of_isPeriodicRing h)

end DartLean
