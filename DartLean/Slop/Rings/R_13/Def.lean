module

public import DartLean.Slop.Products.PiUpperTriangular

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000013`: `T_n(F_q)`, the upper triangular matrices over a finite field

DaRT's `description`, verbatim:

> *"The ring of `n × n` matrices over a finite field `F` whose entries below the diagonal are
> all zero."*

`F` and `n` are **material** parameters — `RING_000013`'s recorded cardinality (`DIM_000003`) is
`$q^{n(n+1)/2}$` and its composition length (`DIM_000002`) is `$n(n+1)/2$`, and its display name
is `$T_n(F_q)$` — so the entry stands for the whole doubly-indexed family and the ring is an
explicit function of `R_13.Param`.  (`q` is DaRT's name for `Nat.card F`.)

`UpperTri.UT n F` (`DartLean/Slop/Products/PiUpperTriangular.lean`) is the repo's standing realization of
"the `n × n` matrices whose entries below the diagonal are zero": its carrier is `Band 0`, i.e.
`M i j = 0` whenever `j < i`, which is DaRT's condition literally.

**`1 < n` is not in DaRT's description, but DaRT's own cells require it** (recorded in
`docs/definition_deviations.md`, row `R_013`).  `RING_000013` records `PROP_000001` ("commutative")
`has_on_left = False` as a *directly input* cell, and `T_1(F) = F` is a commutative field — so
the literal description, which allows `n = 1`, contradicts the entry's own recorded data.  The
sibling entry `RING_000016` (`$T_n(F_2)$`) states the bound explicitly ("`n > 1`"), which is what
fixes the reading taken here.  (`n = 0` is excluded on top of that by the standing nontriviality
convention: DaRT does not consider the trivial ring.) -/

/-- DaRT's free parameters for `RING_000013`: a finite field `F` and the matrix size `n`. -/
structure R_13.Param where
  /-- The coefficient field. -/
  F : Type u
  [field : Field F]
  /-- DaRT: "over a finite field `F`". -/
  [finite : Finite F]
  /-- The matrix size. -/
  n : ℕ
  /-- Not in DaRT's description; forced by its recorded `PROP_000001 = False` cell.  See above. -/
  one_lt_n : 1 < n

attribute [instance] R_13.Param.field R_13.Param.finite

/-- Vacuity guard: an empty `Param` would make every cell about `R_13` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `F = F_2` (lifted into `Type u`)
and `n = 2`. -/
instance R_13.Param.nonempty : Nonempty R_13.Param.{u} :=
  ⟨{ F := ULift.{u} (ZMod 2)
     field := inferInstanceAs (Field (ULift.{u} (ZMod 2)))
     finite := inferInstanceAs (Finite (ULift.{u} (ZMod 2)))
     n := 2
     one_lt_n := Nat.one_lt_two }⟩

instance R_13.nonemptyFin (prm : R_13.Param.{u}) : Nonempty (Fin prm.n) :=
  ⟨⟨0, by have := prm.one_lt_n; omega⟩⟩

/-- **DART `RING_000013`**: the upper triangular `n × n` matrices over a finite field `F`. -/
@[implicit_reducible]
def R_13 (prm : R_13.Param.{u}) : Type u := UpperTri.UT prm.n prm.F

instance (prm : R_13.Param.{u}) : Ring (R_13 prm) :=
  inferInstanceAs (Ring (UpperTri.UT prm.n prm.F))

instance (prm : R_13.Param.{u}) : Nontrivial (R_13 prm) :=
  inferInstanceAs (Nontrivial (UpperTri.UT prm.n prm.F))

attribute [dart_ring] R_13

end DartLean
