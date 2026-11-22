module

public import DartLean.Slop.Products.PiUpperTriangular

@[expose] public section

namespace DartLean

/-! # DART `RING_000016`: `T_n(F_2)`, `n > 1`

DaRT's `description`, verbatim:

> *"`n × n` ring of upper triangular matrices over the field of two elements, `n > 1`"*

`n` is a **material** parameter — `RING_000016`'s recorded cardinality (`DIM_000003`) is
`$2^{n(n+1)/2}$` and its composition length (`DIM_000002`) is `$n(n+1)/2$` — so the ring is an
explicit function of `R_16.Param`.

`UpperTri.UT n (ZMod 2)` (`DartLean/Slop/Products/PiUpperTriangular.lean`) is the repo's standing
realization of the upper triangular matrix ring: its carrier is `Band 0`, i.e. `M i j = 0`
whenever `j < i`.

`Param` carries exactly DaRT's one condition, `1 < n`, and nothing else. -/

/-- DaRT's free parameter for `RING_000016`: the matrix size `n > 1`. -/
structure R_16.Param where
  /-- The matrix size. -/
  n : ℕ
  /-- DaRT: "`n > 1`". -/
  one_lt_n : 1 < n

/-- Vacuity guard: an empty `Param` would make every cell about `R_16` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 2`. -/
instance R_16.Param.nonempty : Nonempty R_16.Param :=
  ⟨{ n := 2, one_lt_n := Nat.one_lt_two }⟩

instance R_16.nonemptyFin (prm : R_16.Param) : Nonempty (Fin prm.n) :=
  ⟨⟨0, by have := prm.one_lt_n; omega⟩⟩

/-- **DART `RING_000016`**: the upper triangular `n × n` matrices over `F_2`, `n > 1`. -/
@[implicit_reducible]
def R_16 (prm : R_16.Param) : Type := UpperTri.UT prm.n (ZMod 2)

instance (prm : R_16.Param) : Ring (R_16 prm) :=
  inferInstanceAs (Ring (UpperTri.UT prm.n (ZMod 2)))

instance (prm : R_16.Param) : Nontrivial (R_16 prm) :=
  inferInstanceAs (Nontrivial (UpperTri.UT prm.n (ZMod 2)))

attribute [dart_ring] R_16

end DartLean
