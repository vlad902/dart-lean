module

public import DartLean.Slop.Products.PiUpperTriangular

@[expose] public section

namespace DartLean

/-! # DART `RING_000014`: `T_n(ℚ)`, the upper triangular matrices over `ℚ`

DaRT's `description`, verbatim:

> *"The ring of `n × n` matrices over `ℚ` whose entries below the diagonal are zero."*

`n` is a **material** parameter — `RING_000014`'s recorded composition length (`DIM_000002`) is
`$n(n+1)/2$` on both sides and its display name is
`$T_n(\mathbb Q)$: the upper triangular matrix ring over $\mathbb Q$` — so the ring is an
explicit function of `R_14.Param`.

`UpperTri.UT n ℚ` (`DartLean/Slop/Products/PiUpperTriangular.lean`) is the repo's standing realization of
"the `n × n` matrices whose entries below the diagonal are zero": its carrier is `Band 0`, i.e.
`M i j = 0` whenever `j < i`, which is DaRT's condition literally.

**`1 < n` is not in DaRT's description, but DaRT's own cells require it** (recorded in
`docs/definition_deviations.md`, row `R_014`).  `RING_000014` records `PROP_000001` ("commutative")
`has_on_left = False` as a *directly input* cell, and `T_1(ℚ) = ℚ` is a commutative field — so
the literal description, which allows `n = 1`, contradicts the entry's own recorded data.  The
sibling entry `RING_000016` (`$T_n(F_2)$`) states the bound explicitly ("`n > 1`"), which is what
fixes the reading taken here.  (`n = 0` is excluded on top of that by the standing nontriviality
convention: DaRT does not consider the trivial ring.) -/

/-- DaRT's free parameter for `RING_000014`: the matrix size `n`. -/
structure R_14.Param where
  /-- The matrix size. -/
  n : ℕ
  /-- Not in DaRT's description; forced by its recorded `PROP_000001 = False` cell.  See above. -/
  one_lt_n : 1 < n

/-- Vacuity guard: an empty `Param` would make every cell about `R_14` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 2`. -/
instance R_14.Param.nonempty : Nonempty R_14.Param :=
  ⟨{ n := 2, one_lt_n := Nat.one_lt_two }⟩

instance R_14.nonemptyFin (prm : R_14.Param) : Nonempty (Fin prm.n) :=
  ⟨⟨0, by have := prm.one_lt_n; omega⟩⟩

/-- **DART `RING_000014`**: the upper triangular `n × n` matrices over `ℚ`. -/
@[implicit_reducible]
def R_14 (prm : R_14.Param) : Type := UpperTri.UT prm.n ℚ

instance (prm : R_14.Param) : Ring (R_14 prm) :=
  inferInstanceAs (Ring (UpperTri.UT prm.n ℚ))

instance (prm : R_14.Param) : Nontrivial (R_14 prm) :=
  inferInstanceAs (Nontrivial (UpperTri.UT prm.n ℚ))

attribute [dart_ring] R_14

end DartLean
