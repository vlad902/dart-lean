module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000048`: `F_p(x)`, the rational function field over `F_p`

DaRT's `description`, verbatim:

> *"ring of rational polynomials over the finite field of `p` elements, `p` prime and `p>2`."*

`p` is a **material** parameter — `RING_000048`'s display name is `$F_p(x)$` — so the ring is an
explicit function of `R_48.Param`.  "the finite field of `p` elements" is `ZMod p` for a prime
`p`, the repo's standing realization of a prime field.

**"rational polynomials" means the rational function field `F_p(x)`, not `F_p[x]`.**
Two of the entry's three authorities override the `description`'s wording:

* the `name` is `$F_p(x)$` — round brackets, the standard notation for the rational function
  field;
* the `notes` read *"Is a field that isn't a perfect field"*, and `F_p[x]` is not a field;

and DaRT's recorded cells agree with them and not with the polynomial ring: composition length
(`DIM_000002`) `1` on both sides, units (`SUBSET_000002`) `$R\setminus\{0\}$`, zero divisors
(`SUBSET_000009`) `$\{0\}$`, Krull dimension `0` — all of which hold of `F_p(x)` and fail for
`F_p[x]` (which has infinite composition length, units `F_p^×`, and Krull dimension `1`).
`RatFunc (ZMod p)` is what is formalized here.

`Param` carries exactly the conditions DaRT states — `p` prime, so that `ZMod p` is a field of
`p` elements, and `p > 2` — and nothing else.  (`p = 2` is DaRT's separate `RING_000219`.) -/

/-- DaRT's free parameter for `RING_000048`: the odd prime `p`. -/
structure R_48.Param where
  /-- The characteristic. -/
  p : ℕ
  /-- DaRT: "the finite field of `p` elements", which forces `p` prime. -/
  prime : p.Prime
  /-- DaRT: "`p>2`". -/
  two_lt : 2 < p

/-- Vacuity guard: an empty `Param` would make every cell about `R_48` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `p = 3`. -/
instance R_48.Param.nonempty : Nonempty R_48.Param :=
  ⟨{ p := 3, prime := Nat.prime_three, two_lt := by norm_num }⟩

instance R_48.factPrime (prm : R_48.Param) : Fact prm.p.Prime := ⟨prm.prime⟩

/-- **DART `RING_000048`**: the rational function field `F_p(x)`. -/
@[implicit_reducible]
def R_48 (prm : R_48.Param) : Type := RatFunc (ZMod prm.p)

noncomputable instance (prm : R_48.Param) : Field (R_48 prm) :=
  inferInstanceAs (Field (RatFunc (ZMod prm.p)))

instance (prm : R_48.Param) : Nontrivial (R_48 prm) :=
  inferInstanceAs (Nontrivial (RatFunc (ZMod prm.p)))

attribute [dart_ring] R_48

end DartLean
