module

public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

@[implicit_reducible]
def R_184 := PowerSeries ℚ

noncomputable instance : CommRing R_184 := inferInstanceAs (CommRing (PowerSeries ℚ))

instance : Nontrivial R_184 := inferInstanceAs (Nontrivial (PowerSeries ℚ))

-- `PowerSeries ℚ` is *not* countable: it has cardinality `𝔠` (`R_184_card_eq` in `Dimension.lean`),
-- which is what DART's `PROP_000149 = false` for this ring records; see `P_149.lean`.

-- DART lists no Jacobson radical for `R_184` (it's `(X)`, not `{0}`, matching `R_27`).
-- DART also lists no `Units` set for `R_184`, so no `R_184_units_eq` either.

attribute [dart_ring] R_184

end DartLean
