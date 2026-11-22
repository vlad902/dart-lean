module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000009`: `ℤ/(n)` for a squarefree `n` with two prime divisors

DaRT's `description`, verbatim:

> *"Quotient ring of the integers `ℤ` by an ideal `(n)` where `n` is a squarefree number
> divisible by two primes."*

`n` is a **material** parameter — `RING_000009`'s recorded cardinality (`DIM_000003`) is `$n$`
and its display name is `$\mathbb Z/(n)$, $n$ squarefree and not prime` — so the ring is an
explicit function of `R_9.Param`.

`ZMod prm.n` is the repo's standing realization of DaRT's "quotient of `ℤ` by `(n)`", as already
used for `RING_000102` (`R_102 := ZMod 2`).

**Description vs. display name.**
DaRT states the parameter twice — the `description` says "a squarefree number divisible by two
primes", the `name` says "`n` squarefree and not prime" — and the two pick out the same `n`: a
squarefree `n` is a product of distinct primes, so "not prime" is exactly "at least two of them".
(`n = 1` is not a discrepancy: DaRT does not consider the trivial ring.)

`two_primes` transcribes "divisible by two primes" as *at least two distinct* primes dividing `n`.
That this is the intended reading, rather than *exactly* two, is settled by DaRT's own
`DIM_000002 = Ω(n)` — a cell recorded as a function of `n` would read `2` if the count were fixed —
and by `RING_000053`, the sibling entry, which writes the same hypothesis out as "divisible by
**at least two different primes**".

Nothing beyond that is assumed; in particular `1 < n` is *derived* (`R_9.Param.one_lt`), not
posited. -/

/-- DaRT's free parameter for `RING_000009`: a squarefree `n` divisible by two primes. -/
structure R_9.Param where
  /-- The modulus. -/
  n : ℕ
  /-- DaRT: "`n` is a squarefree number ...". -/
  squarefree : Squarefree n
  /-- DaRT: "... divisible by two primes". -/
  two_primes : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n

/-- Vacuity guard: an empty `Param` would make every cell about `R_9` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 6 = 2 · 3`. -/
instance R_9.Param.nonempty : Nonempty R_9.Param :=
  ⟨{ n := 6
     squarefree := by decide +kernel
     two_primes := ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide, by decide⟩ }⟩

/-- `1 < n`: `n` is nonzero (`Squarefree 0` is false) and divisible by a prime, so `2 ≤ n`. -/
theorem R_9.Param.one_lt (prm : R_9.Param) : 1 < prm.n := by
  obtain ⟨p, _, hp, _, _, hpn, _⟩ := prm.two_primes
  exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero prm.squarefree.ne_zero) hpn)

instance R_9.factOneLt (prm : R_9.Param) : Fact (1 < prm.n) := ⟨prm.one_lt⟩

/-- **DART `RING_000009`**: `ℤ/(n)` for a squarefree `n` divisible by two primes. -/
@[implicit_reducible]
def R_9 (prm : R_9.Param) : Type := ZMod prm.n

instance (prm : R_9.Param) : CommRing (R_9 prm) :=
  inferInstanceAs (CommRing (ZMod prm.n))

instance (prm : R_9.Param) : Nontrivial (R_9 prm) :=
  inferInstanceAs (Nontrivial (ZMod prm.n))

attribute [dart_ring] R_9

end DartLean
