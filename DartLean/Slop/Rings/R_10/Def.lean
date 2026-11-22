module

public import Mathlib.Data.ZMod.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000010`: `ℤ/(pᵏ)` for a prime `p` and `k > 1`

DaRT's `description`, verbatim:

> *"Quotient ring of the integers `ℤ` by an ideal `(n)` where `n = p^k` for some prime number
> `p`, natural number `k > 1`."*

`p` and `k` are **material** parameters — `RING_000010`'s recorded cardinality (`DIM_000003`) is
`$p^k$` and its display name is `$\mathbb Z/(p^k)$, $p$ a prime, $k>1$` — so the ring is an
explicit function of `R_10.Param`.

`ZMod (prm.p ^ prm.k)` is the repo's standing realization of DaRT's "quotient of `ℤ` by `(n)`",
as already used for `RING_000102` (`R_102 := ZMod 2`).

`Param` carries exactly DaRT's two conditions, `p` prime and `1 < k`, and nothing else. -/

/-- DaRT's free parameters for `RING_000010`: a prime `p` and an exponent `k > 1`. -/
structure R_10.Param where
  /-- The prime. -/
  p : ℕ
  /-- DaRT: "for some prime number `p`". -/
  prime : p.Prime
  /-- The exponent. -/
  k : ℕ
  /-- DaRT: "natural number `k > 1`". -/
  one_lt_k : 1 < k

/-- The member `p = 2`, `k = 2`, i.e. `ℤ/4`.  This is the only place a concrete parameter may
appear: it is the vacuity guard's witness, and the universe-lifted `MP_14` witness `Z4Witness`
(`DartLean/Slop/Rings/R_10/ArtinianChainWitness.lean`). -/
def R_10.Param.two_two : R_10.Param :=
  { p := 2, prime := Nat.prime_two, k := 2, one_lt_k := Nat.one_lt_two }

/-- Vacuity guard: an empty `Param` would make every cell about `R_10` vacuously true. -/
instance R_10.Param.nonempty : Nonempty R_10.Param := ⟨R_10.Param.two_two⟩

/-- `1 < pᵏ`, since `1 < p` and `k ≠ 0`. -/
theorem R_10.Param.one_lt_pow (prm : R_10.Param) : 1 < prm.p ^ prm.k := by
  have hk := prm.one_lt_k
  exact Nat.one_lt_pow (by omega) prm.prime.one_lt

instance R_10.factOneLt (prm : R_10.Param) : Fact (1 < prm.p ^ prm.k) := ⟨prm.one_lt_pow⟩

/-- **DART `RING_000010`**: `ℤ/(pᵏ)` for a prime `p` and `k > 1`. -/
@[implicit_reducible]
def R_10 (prm : R_10.Param) : Type := ZMod (prm.p ^ prm.k)

instance (prm : R_10.Param) : CommRing (R_10 prm) :=
  inferInstanceAs (CommRing (ZMod (prm.p ^ prm.k)))

instance (prm : R_10.Param) : Nontrivial (R_10 prm) :=
  inferInstanceAs (Nontrivial (ZMod (prm.p ^ prm.k)))

attribute [dart_ring] R_10

end DartLean
