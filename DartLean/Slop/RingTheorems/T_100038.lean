module

public import DartLean.Ring
public import DartLean.RingProperties.P_152.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is Boolean `<==>` has Idempotents `$R$`."*

**Definitional, in DaRT's own words.** `PROP_000152` is "*for every `x ∈ R`, `x² = x`*" and
`SUBSET_000004` (Idempotents) is "*the set of elements `x` satisfying `x² = x`*"; the rule says
the second is all of `R` exactly when the first holds. It is the exact companion of the already
recorded `LOG_000486` (`strongly connected ⟺ idempotents $\{0,1\}$`), which pairs the *other*
natural idempotent set with its property. `citation: []`, as for `LOG_000486` itself.

**Strengthening.** DaRT's proposal is already `variety: 1`, and both sides unfold to the same
`∀ a, a * a = a`, so there is nothing to weaken.

**Data caveat.** DaRT compares subset cells as *strings*
(`ring_subset_contradictions(Y) :- ring_subset_deduced(A,Y), ring_subset_deduced(B,Y), A!=B.`),
and `RING_000102` = `ℤ/(2)` records its idempotents as `$\{0,1\}$`, which for `𝔽₂` is the same
set as `$R$` but a different string. In `𝔽₂`, `idempotents R = Set.univ` and
`idempotents R = {0, 1}` are the same true statement, but DaRT would report a spurious
contradiction on that one cell until it is normalized to `$R$`. -/
@[dart_ring_theorem]
theorem T_100038 : P_152 R ↔ idempotents R = Set.univ := by
  constructor
  · intro h
    exact Set.eq_univ_of_forall h
  · intro h a
    exact Set.eq_univ_iff_forall.mp h a

end DartLean
