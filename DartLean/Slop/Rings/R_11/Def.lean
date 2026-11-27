module

public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace DartLean

/-! # DART `RING_000011`: `M_n(F_2)`

DaRT's `description`, verbatim:

> *"The ring of `n × n` matrices with entries from `F_2`, the field of two elements, with `n>1`"*

`n` is a **material** parameter — `RING_000011`'s recorded cardinality (`DIM_000003`) is
`$2^{n^2}$` and its composition length (`DIM_000002`) is `$n$`, both on the left and on the
right — so the entry stands for the whole indexed family and the ring is an explicit function of
`R_11.Param`.

`1 < n` is DaRT's stated bound. -/

/-- DaRT's free parameter for `RING_000011`: the matrix size `n`. -/
structure R_11.Param where
  /-- The matrix size. -/
  n : ℕ
  /-- DaRT: "with `n>1`". -/
  one_lt_n : 1 < n

/-- Vacuity guard: an empty `Param` would make every cell about `R_11` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 2`. -/
instance R_11.Param.nonempty : Nonempty R_11.Param :=
  ⟨{ n := 2, one_lt_n := Nat.one_lt_two }⟩

instance R_11.nonemptyFin (prm : R_11.Param) : Nonempty (Fin prm.n) :=
  ⟨⟨0, by have := prm.one_lt_n; omega⟩⟩

/-- **DART `RING_000011`**: the `n × n` matrices over `F_2`. -/
@[implicit_reducible]
def R_11 (prm : R_11.Param) : Type := Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)

instance (prm : R_11.Param) : Ring (R_11 prm) :=
  inferInstanceAs (Ring (Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)))

instance (prm : R_11.Param) : Nontrivial (R_11 prm) :=
  inferInstanceAs (Nontrivial (Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)))

attribute [dart_ring] R_11

end DartLean
