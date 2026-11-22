module

public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000008`: `ℤ/(p)` for an odd prime `p`

DaRT's `description`, verbatim:

> *"The ring quotient of the integers `ℤ` by an ideal `(p)` where `p` is an odd prime number."*

`p` is a **material** parameter — it appears in `RING_000008`'s own recorded data
(`DIM_000003`, cardinality, is `$p$`) and in its display name `$\mathbb Z/(p)$, $p$ an odd
prime` — so the entry stands for the whole indexed family, and the ring is an explicit function
of `R_8.Param` rather than of a chosen representative.  Every cell about it is stated for an
arbitrary `prm`.

`ZMod prm.p` is the repo's standing realization of DaRT's "quotient of `ℤ` by `(n)`", as
already used for `RING_000102` (`R_102 := ZMod 2`, DaRT's `ℤ/(2)`).

`Param` carries exactly the two conditions DaRT states — prime, and odd — and nothing else. -/

/-- DaRT's free parameter for `RING_000008`: an odd prime `p`. -/
structure R_8.Param where
  /-- The modulus. -/
  p : ℕ
  /-- DaRT: "`p` is a ... prime number". -/
  prime : p.Prime
  /-- DaRT: "`p` is an odd ...". -/
  odd : Odd p

/-- Vacuity guard: an empty `Param` would make every cell about `R_8` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `p = 3`. -/
instance R_8.Param.nonempty : Nonempty R_8.Param :=
  ⟨{ p := 3, prime := Nat.prime_three, odd := ⟨1, rfl⟩ }⟩

instance R_8.factPrime (prm : R_8.Param) : Fact prm.p.Prime := ⟨prm.prime⟩

/-- **DART `RING_000008`**: `ℤ/(p)` for an odd prime `p`. -/
@[implicit_reducible]
def R_8 (prm : R_8.Param) : Type := ZMod prm.p

/-- `ℤ/(p)` is a field, `p` being prime. -/
instance (prm : R_8.Param) : Field (R_8 prm) :=
  inferInstanceAs (Field (ZMod prm.p))

instance (prm : R_8.Param) : Nontrivial (R_8 prm) :=
  inferInstanceAs (Nontrivial (ZMod prm.p))

attribute [dart_ring] R_8

end DartLean
