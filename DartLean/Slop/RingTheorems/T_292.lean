module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_117.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- An Artinian (commutative) local ring is Cohen-Macaulay.

`IsCohenMacaulayLocalRing A` is `ringKrullDim A = IsLocalRing.depth (ModuleCat.of A A)`, and
`isCohenMacaulayLocalRing_of_ringKrullDim_le_depth` (mathlib PR #26218) reduces this to the `≤`
direction, the other inequality being `depth_le_ringKrullDim` (PR #26214). Here the `≤` direction
is free: an Artinian ring is Noetherian of Krull dimension `≤ 0` (`isArtinianRing_iff_krullDimLE_zero`,
Stacks 00KH), and `IsLocalRing.depth` is valued in `ℕ∞`, so `ringKrullDim A ≤ 0 ≤ depth A`. In
other words a zero-dimensional Noetherian local ring is Cohen-Macaulay for the degenerate reason
that its depth cannot be negative — no regular sequence needs to be produced. -/
theorem isCohenMacaulayLocalRing_of_isArtinianRing (A : Type u) [CommRing A] [IsArtinianRing A]
    [IsLocalRing A] : IsCohenMacaulayLocalRing A := by
  have : Ring.KrullDimLE 0 A := isArtinianRing_iff_krullDimLE_zero.mp inferInstance
  apply isCohenMacaulayLocalRing_of_ringKrullDim_le_depth
  refine le_trans (Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 0 A›) ?_
  simp

/-- DART `LOG_000292`: *"ring is Artinian on the left or right AND ring is commutative ===> ring
is Cohen-Macaulay."*

`P_63` (Artinian) carries DART side code 4 ("left or right"), which this repo spells
`P_63.left R ∨ P_63.right R`; `P_1` (commutative) and `P_117` (Cohen-Macaulay) are side 0. Once
commutativity is in hand the disjunction collapses via
`RingProperty.left_iff_right_of_isMulCommutative`, so the content is: a commutative Artinian ring
is Cohen-Macaulay.

`P_117` is `IsNoetherianRing R ∧ IsCohenMacaulayRing R`. The Noetherian conjunct is **not** an
extra hypothesis — it is free from the Artinian hypothesis by Hopkins-Levitzki
(`instIsNoetherianRingOfIsArtinianRing`). For the second conjunct, `IsCohenMacaulayRing R` is
"`Localization.AtPrime p` is `IsCohenMacaulayLocalRing` for every prime `p`"; each such
localization of an Artinian ring is again Artinian (`IsArtinianRing.localization_artinian`) and
local, so `isCohenMacaulayLocalRing_of_isArtinianRing` above applies. -/
@[dart_ring_theorem]
theorem T_292 : (P_63.left R ∨ P_63.right R) ∧ P_1 R → P_117 R := by
  rintro ⟨hart, hcomm⟩
  have hA : P_63.left R :=
    hart.elim id fun h ↦ (RingProperty.left_iff_right_of_isMulCommutative (P := P_63) hcomm).mpr h
  dsimp [P_63, P_1, P_117] at *
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine ⟨hcomm, inferInstance, ⟨fun p hp ↦ ?_⟩⟩
  exact isCohenMacaulayLocalRing_of_isArtinianRing (Localization.AtPrime p)

end DartLean
