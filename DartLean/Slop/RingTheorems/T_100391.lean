module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.TauCetiBridge.GringExcellent
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

universe u

namespace DartLean

/-- **A commutative Artinian ring is a G-ring.**  This is TauCeti's `IsGRing.of_isArtinianRing`
through the bridge `isGrothendieckRing_iff_isGRing`: an Artinian ring is Noetherian and each
`R_p` is its own completion, so its formal fibres are geometrically regular. -/
theorem isGrothendieckRing_of_isArtinianRing (R : Type u) [CommRing R] [IsArtinianRing R] :
    IsGrothendieckRing R :=
  (isGrothendieckRing_iff_isGRing R).mpr inferInstance

/-- **T_100391** (not a DaRT `LOG` id; the proposed row is `T_100391/LOG.yaml`): *"ring is
commutative AND ring is Artinian on the left and right `===>` ring is Grothendieck."*

Source: the Stacks Project, Tag 07QS (a Noetherian complete local ring is excellent, in
particular a G-ring), applied to each `R_𝔪`, which is Artinian local and so equal to its own
completion; also H. Matsumura, *Commutative Ring Theory*, §32, p. 260.

**Strengthening.** Only the left-Artinian conjunct is used (for a commutative ring the two sides
coincide), so `T_100391_left` drops the right-hand hypothesis; the DaRT row is unchanged. -/
theorem T_100391_left {R : Type u} [Ring R] (h : P_1 R ∧ P_63.left R) : P_133 R := by
  obtain ⟨hc, hart⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsArtinianRing R := hart
  exact ⟨hc', isGrothendieckRing_of_isArtinianRing R⟩

/-- **T_100391**, the DaRT row as stated (Artinian on both sides); see `T_100391_left`. -/
@[dart_ring_theorem]
theorem T_100391 {R : Type u} [Ring R] (h : P_1 R ∧ P_63.left R ∧ P_63.right R) : P_133 R :=
  T_100391_left ⟨h.1, h.2.1⟩

end DartLean
