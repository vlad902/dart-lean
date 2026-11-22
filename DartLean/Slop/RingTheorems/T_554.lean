module

public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingTheorems.T_390
public import DartLean.Slop.RingTheorems.T_553
public import DartLean.Slop.RingTheorems.T_558

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000554`: "ring is semi-Artinian on the right AND ring is self-injective on the left
or right ===> ring is semi-Noetherian on the left".

**Sidedness (a mixed-side rule).** `PROP_000177` (semi-Artinian) carries DART side code `3`, i.e.
`.right` directly; `PROP_000080` (self-injective) carries side code `4` ("on the left or right"),
i.e. `.left R ∨ .right R`; `PROP_000176` (semi-Noetherian) carries side code `2`, i.e. `.left`
directly. The rule is `P_177.right R ∧ (P_80.left R ∨ P_80.right R) → P_176.left R`.

**Chain.**

* `T_553` (itself a chain-derived rule for `LOG_000553`) turns the hypothesis directly into
  `P_82.left R` (`R` is left perfect).
* The `perfect ⟹ left max ring` half of `T_390` (`T_390_perfect_imp_max`, Nakayama for a left
  T-nilpotent radical) turns that into `R` being a left max ring, `P_148.left R`.
* `T_558` (a left max ring is left semi-Noetherian, the "module = a nonzero left ideal" special
  case of the max-ring condition) finishes: `P_148.left R → P_176.left R`.

The statement matches `P_177.right R ∧
(P_80.left R ∨ P_80.right R) → P_82.left R → P_148.left R → P_176.left R`. -/
@[dart_ring_theorem]
theorem T_554 : P_177.right R ∧ (P_80.left R ∨ P_80.right R) → P_176.left R := fun h =>
  T_558 (T_390_perfect_imp_max (T_553 h))

end DartLean
