module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # `Mₙ(R_83)` is clean (`PROP_000052`), `n = [F' : F]`

The "if" half of J. Šter, *The clean property is not a Morita invariant*, Journal of Algebra
**420** (2014), 15–38, **Theorem 6.2** (p. 33): *`Mₖ(S)` is clean iff `n ∣ k`*, at `k = n`.
Together with `not_P_52_R_83` (the `k = 1` "only if" instance) this is exactly why cleanness is
neither Morita invariant (`MP_1`) nor inherited by full corners (`MP_8`): `R_83` is the full
corner of `Mₙ(R_83)` at `E₀₀`.

Proved in `DartLean/Slop/EventuallyToeplitz/` (overview in `Assembly.lean`): Theorem 5.4 over any clean base
(no separativity), `C = f₁Tf₁` clean, `C ≅ C^{n+1}` built by hand in `End_F(V)` (no `K₀`), and the
scalar case of Theorem 6.2. -/

end DartLean
