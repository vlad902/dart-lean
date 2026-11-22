module

public import DartLean.Attributes
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

namespace DartLean

/-! # DART `RING_000098`: `ℚ[x_1, …, x_n]`, `n > 1`

DaRT's `description`, verbatim:

> *"The polynomial ring in `n` variables, `n > 1` over the rational numbers"*

`n` is a **material** parameter — `RING_000098`'s recorded Krull dimension (`DIM_000001`, and the
`krull_dim` field of the entry itself) is `$n$`, and its display name is
`$\mathbb Q[x_1, x_2,\ldots, x_n]$` — so the ring is an explicit function of `R_98.Param`.

`MvPolynomial (Fin n) ℚ` is the repo's standing realization of a polynomial ring in `n`
commuting variables.

`Param` carries exactly DaRT's one condition, `1 < n`, and nothing else. -/

/-- DaRT's free parameter for `RING_000098`: the number of variables `n > 1`. -/
structure R_98.Param where
  /-- The number of variables. -/
  n : ℕ
  /-- DaRT: "`n > 1`". -/
  one_lt_n : 1 < n

/-- Vacuity guard: an empty `Param` would make every cell about `R_98` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 2`. -/
instance R_98.Param.nonempty : Nonempty R_98.Param :=
  ⟨{ n := 2, one_lt_n := Nat.one_lt_two }⟩

/-- **DART `RING_000098`**: `ℚ[x_1, …, x_n]` with `n > 1`. -/
@[implicit_reducible]
def R_98 (prm : R_98.Param) : Type := MvPolynomial (Fin prm.n) ℚ

noncomputable instance (prm : R_98.Param) : CommRing (R_98 prm) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin prm.n) ℚ))

instance (prm : R_98.Param) : Nontrivial (R_98 prm) :=
  inferInstanceAs (Nontrivial (MvPolynomial (Fin prm.n) ℚ))

instance (prm : R_98.Param) : IsDomain (R_98 prm) :=
  inferInstanceAs (IsDomain (MvPolynomial (Fin prm.n) ℚ))

attribute [dart_ring] R_98

end DartLean
