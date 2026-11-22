module

public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace DartLean

/-! # DART `RING_000011`: `M_n(F_2)`

DaRT's `description`, verbatim:

> *"The ring of `n × n` matrices with entries from `F_2`, the field of two elements"*

`n` is a **material** parameter — `RING_000011`'s recorded cardinality (`DIM_000003`) is
`$2^{n^2}$` and its composition length (`DIM_000002`) is `$n$`, both on the left and on the
right — so the entry stands for the whole indexed family and the ring is an explicit function of
`R_11.Param`.

**`1 < n` is not in DaRT's description, but DaRT's own cells require it** (recorded in
`docs/definition_deviations.md`, row `R_011`).  `RING_000011` records `PROP_000001` ("commutative")
`has_on_left = False` as a *directly input* cell, and `M_1(F_2) = F_2` is a commutative field —
so the literal description, which allows `n = 1`, contradicts the entry's own recorded data.
The sibling entries state the bound explicitly (`RING_000012`, `$M_n(\mathbb Q)$: "`n` a natural
number greater than `1`"; `RING_000016`, `$T_n(F_2)$: "`n > 1`"), which is what fixes the reading
taken here.  (`n = 0` is excluded on top of that by the standing nontriviality convention: DaRT
does not consider the trivial ring.) -/

/-- DaRT's free parameter for `RING_000011`: the matrix size `n`. -/
structure R_11.Param where
  /-- The matrix size. -/
  n : ℕ
  /-- Not in DaRT's description; forced by its recorded `PROP_000001 = False` cell.  See above. -/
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
