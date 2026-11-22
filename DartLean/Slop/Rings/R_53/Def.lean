module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000053`: `ℤ/(n)`, `n` divisible by two primes and by a square

DaRT's `description`, verbatim:

> *"The quotient of the integers by an ideal `(n)` where `n > 1` is divisible by at least two
> different primes, and `n` isn't squarefree"*

`n` is a **material** parameter — `RING_000053`'s recorded cardinality (`DIM_000003`) is `$n$`,
its composition length (`DIM_000002`) is `$\Omega(n)$` on both sides, and its display name is
`$\mathbb Z/(n)$, $n$ divisible by two primes and a square` — so the ring is an explicit function
of `R_53.Param`.

`ZMod prm.n` is the repo's standing realization of DaRT's "quotient of `ℤ` by `(n)`", as already
used for `RING_000102` (`R_102 := ZMod 2`), `RING_000008`, `RING_000009` and `RING_000010`.

`Param` carries exactly DaRT's three conditions — `1 < n`, at least two distinct prime divisors,
not squarefree — and nothing else.  This is the sibling of `RING_000009` (`n` squarefree with two
prime divisors); together the two exhaust the `n` with at least two prime factors. -/

/-- DaRT's free parameter for `RING_000053`: a non-squarefree `n > 1` with two prime divisors. -/
structure R_53.Param where
  /-- The modulus. -/
  n : ℕ
  /-- DaRT: "`n > 1`". -/
  one_lt : 1 < n
  /-- DaRT: "divisible by at least two different primes". -/
  two_primes : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n
  /-- DaRT: "`n` isn't squarefree". -/
  not_squarefree : ¬ Squarefree n

/-- Vacuity guard: an empty `Param` would make every cell about `R_53` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 12 = 2² · 3`. -/
instance R_53.Param.nonempty : Nonempty R_53.Param :=
  ⟨{ n := 12
     one_lt := by decide
     two_primes := ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide, by decide⟩
     not_squarefree := by decide +kernel }⟩

instance R_53.factOneLt (prm : R_53.Param) : Fact (1 < prm.n) := ⟨prm.one_lt⟩

/-- **DART `RING_000053`**: `ℤ/(n)` for a non-squarefree `n > 1` with two prime divisors. -/
@[implicit_reducible]
def R_53 (prm : R_53.Param) : Type := ZMod prm.n

instance (prm : R_53.Param) : CommRing (R_53 prm) :=
  inferInstanceAs (CommRing (ZMod prm.n))

instance (prm : R_53.Param) : Nontrivial (R_53 prm) :=
  inferInstanceAs (Nontrivial (ZMod prm.n))

attribute [dart_ring] R_53

end DartLean
