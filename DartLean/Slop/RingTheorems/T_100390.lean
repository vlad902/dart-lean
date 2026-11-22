module

public import DartLean.RingProperties.P_160.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.RingProperties.P_161.Def
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

universe u

namespace DartLean

/-- **T_100390** (not a DaRT `LOG` id; the proposed row is `T_100390/LOG.yaml`): *"ring is discrete
valuation ring AND ring is complete local `<==>` ring is complete discrete valuation ring."*

No published source (`citation: []`).  With this repo's `P_161` (a *discrete* valuation ring,
complete for the valuation topology, read as `IsAdicComplete (maximalIdeal R) R`, since the
valuation balls of a DVR are the powers of its maximal ideal) both sides unfold to the same data:
a DVR whose maximal-ideal-adic topology is complete.  DaRT's own definition text of
`PROP_000161` omits "discrete"; the iff is for the reading the name states.  Statement identical
to the entry. -/
@[dart_ring_theorem]
theorem T_100390 {R : Type u} [Ring R] : P_160 R ∧ P_143 R ↔ P_161 R := by
  constructor
  · rintro ⟨⟨hc, hdom, hdvr⟩, ⟨_, _, hcomp⟩⟩
    exact ⟨hc, hdom, hdvr, hcomp⟩
  · rintro ⟨hc, hdom, hdvr, hcomp⟩
    exact ⟨⟨hc, hdom, hdvr⟩, ⟨hc, inferInstance, hcomp⟩⟩

end DartLean
