module

public import DartLean.RingProperties.P_78.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingTheorems.T_86
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingTheorems.T_136

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000088`: *"ring is pseudo-Frobenius on the right **and** ring is pseudo-Frobenius on
the left or right `===>` ring is semiperfect."*

**Stated without DART's redundant conjunct.** The first hypothesis (`ring_deduced("has", 3, 78)`)
already implies the second (`ring_deduced("has", 4, 78)`, its disjunction with the other side), so
`LOG_000088` carries exactly the content of the one-sided rule proved here. Following this repo's
conventions, DART's "on the right" is rendered `.left` (mirroring the whole rule at once).
`PROP_000025` (semiperfect) is a `SymmetricRingProperty`, so the conclusion is unsuffixed.

**Chain**: `P_25 R` unfolds to `P_24 R ∧ P25.LiftRad R` (semilocal ∧ lift/rad), and
`T_103` (`LOG_000103`) repackages that as `P_26 R ∧ P_24 R` for a quotient-idempotent-indexed
`P_26` ("lift/rad", stated slightly differently) — so both conjuncts can be produced independently
from `P_78.left R = Module.Injective R R ∧ P_103.left R`:

* **semilocal (`P_24 R`).** `T_86` (`LOG_000086`, PF `⟺` essential socle ∧ self-injective ∧
  semilocal) hands this straight back as the third component of its `mp` direction — no new work.
* **lift/rad (`P_26 R`).** Self-injectivity (`Module.Injective R R`, the first component of
  `P_78.left R`) gives continuity by `T_89` (`LOG_000089`), continuity gives semiregularity by
  `T_136` (`LOG_000136`, Utumi's theorem), and `T_132` (`LOG_000132`) splits semiregularity into
  exactly `P_26 R ∧ P_31 R` (lift/rad ∧ top regular); the first component is what is needed.

`T_103.mpr` then recombines the two into `P_25 R`. -/
@[dart_ring_theorem]
theorem T_88 : P_78.left R → P_25 R := by
  intro h
  obtain ⟨hsi, hfc⟩ := id h
  have hcont : P_92.left R := T_89 hsi
  have hsemireg : P_50 R := T_136 (Or.inl hcont)
  have hlift : P_26 R := (T_132.mp hsemireg).1
  have hsemilocal : P_24 R := (T_86.mp h).2.2
  exact T_103.mpr ⟨hlift, hsemilocal⟩

end DartLean
