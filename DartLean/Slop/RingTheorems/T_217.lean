module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingTheorems.T_136

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000217`: "ring is self-injective on the right AND ring is semilocal ===> ring is
semiperfect".

**Sidedness.** `PROP_000080` (self-injective) carries DART side code `3` ("on the right"), i.e.
`.right` directly; `PROP_000024` (semilocal) and `PROP_000025` (semiperfect) are both
`symmetric: true` in DART. The rule is `P_80.right R ∧ P_24 R → P_25 R`.

This file composes existing
chain-derived theorems (rather than routing directly through Utumi's theorem `J(R) = Z(R)`,
idempotents lift modulo `J(R)` for a one-sided self-injective ring).

**Chain.**

* `T_89` (`LOG_000089`): a *left* self-injective ring is left continuous, `P_80.left R → P_92.left
  R`. Applied at `Rᵐᵒᵖ`, this reads `P_80.left Rᵐᵒᵖ → P_92.left Rᵐᵒᵖ`, i.e. (by definition of
  `.right`) `P_80.right R → P_92.right R`.
* `T_136` (`LOG_000136`, Utumi's theorem): continuous on the left or right implies semiregular,
  `P_92.left R ∨ P_92.right R → P_50 R`; feed it the right disjunct just obtained.
* `T_132` (`LOG_000132`): semiregular unfolds as lift/rad ∧ top regular, `P_50 R ↔ P_26 R ∧ P_31
  R`; take the lift/rad conjunct `P_26 R`.
* `T_103` (`LOG_000103`): semiperfect unfolds as lift/rad ∧ semilocal, `P_25 R ↔ P_26 R ∧ P_24 R`;
  combine `P_26 R` with the semilocal hypothesis to close. -/
@[dart_ring_theorem]
theorem T_217 : P_80.right R ∧ P_24 R → P_25 R := by
  rintro ⟨hinj, hsemilocal⟩
  have hcont : P_92.right R := T_89 (R := Rᵐᵒᵖ) hinj
  have h50 : P_50 R := T_136 (Or.inr hcont)
  have h26 : P_26 R := (T_132.mp h50).1
  exact T_103.mpr ⟨h26, hsemilocal⟩

end DartLean
