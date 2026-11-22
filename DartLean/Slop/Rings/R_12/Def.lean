module

public import Mathlib.Algebra.Field.Rat
public import DartLean.Attributes
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace DartLean

/-! # DART `RING_000012`: `M_n(ℚ)`, `n > 1`

DaRT's `description`, verbatim:

> *"The ring of `n × n` matrices with entries from `ℚ`, and `n` a natural number greater
> than `1`"*

`n` is a **material** parameter — `RING_000012`'s recorded composition length (`DIM_000002`) is
`$n$` on both sides — so the ring is an explicit function of `R_12.Param`.

`Param` carries exactly DaRT's one condition, `1 < n`, and nothing else. -/

/-- DaRT's free parameter for `RING_000012`: the matrix size `n > 1`. -/
structure R_12.Param where
  /-- The matrix size. -/
  n : ℕ
  /-- DaRT: "`n` a natural number greater than `1`". -/
  one_lt_n : 1 < n

/-- Vacuity guard: an empty `Param` would make every cell about `R_12` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 2`. -/
instance R_12.Param.nonempty : Nonempty R_12.Param :=
  ⟨{ n := 2, one_lt_n := Nat.one_lt_two }⟩

instance R_12.nonemptyFin (prm : R_12.Param) : Nonempty (Fin prm.n) :=
  ⟨⟨0, by have := prm.one_lt_n; omega⟩⟩

/-- **DART `RING_000012`**: the `n × n` matrices over `ℚ`, `n > 1`. -/
@[implicit_reducible]
def R_12 (prm : R_12.Param) : Type := Matrix (Fin prm.n) (Fin prm.n) ℚ

instance (prm : R_12.Param) : Ring (R_12 prm) :=
  inferInstanceAs (Ring (Matrix (Fin prm.n) (Fin prm.n) ℚ))

instance (prm : R_12.Param) : Nontrivial (R_12 prm) :=
  inferInstanceAs (Nontrivial (Matrix (Fin prm.n) (Fin prm.n) ℚ))

attribute [dart_ring] R_12

end DartLean
