module

public import DartLean.Slop.Rings.R_210.Def

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000211`: a non-atomic polynomial ring

DaRT's `description`, verbatim:

> *"The polynomial ring of `R_{210}` in a single variable."*

DaRT's name for the ring is *"Non-atomic polynomial ring"*.

Citation recorded by DaRT on this ring's `PROP_000124` cell: `CITE_000694` = M. Roitman,
*Polynomial extensions of atomic domains*, J. Pure Appl. Algebra **87** (1993), 187–199, with
location **Example 5.1** (pp. 196–197) — the same citation and location as its parent
`RING_000210`, which is right: Example 5.1 is where `A` is built and where `A[X]` is shown to be
non-atomic.

## No new free parameter

`RING_000211` is defined *from* `RING_000210` — it is `R_210[t]` — so it introduces **no new
datum**: it reuses `R_210`'s own `R_210.Param`, passing along the same `prm` rather than
introducing a fresh one: `R_211.Param` is an `abbrev` for it.

Roitman's Example 5.1 concludes that `A[X]` is not atomic, which is DaRT's `input` cell
`PROP_000124` (atomic domain) **False** for this ring; that is not proved here, this file only
*defines* the ring.  DaRT's other two `input` cells for it, `PROP_000001` (commutative) and
`PROP_000008` (domain), are the `CommRing`/`IsDomain` instances below.
-/

/-- `R_211` is indexed by `R_210`'s parameters. -/
abbrev R_211.Param := R_210.Param.{u}

/-- DART `RING_000211`: the polynomial ring `R_210[t]` in one variable over `RING_000210`. -/
@[implicit_reducible]
noncomputable def R_211 (prm : R_211.Param.{u}) : Type u := Polynomial (R_210 prm)

noncomputable instance (prm : R_210.Param.{u}) : CommRing (R_211 prm) :=
  inferInstanceAs (CommRing (Polynomial (R_210 prm)))

instance (prm : R_210.Param.{u}) : IsDomain (R_211 prm) :=
  inferInstanceAs (IsDomain (Polynomial (R_210 prm)))

instance (prm : R_210.Param.{u}) : Nontrivial (R_211 prm) :=
  inferInstanceAs (Nontrivial (Polynomial (R_210 prm)))

attribute [dart_ring] R_211

end DartLean
