module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Valuation.GillLocalFGC
public import DartLean.Slop.RingTheorems.T_505

@[expose] public section

universe u

namespace DartLean

/-! # `T_100124` — a local ring is FGC iff it is an almost maximal valuation ring

**Citation** (`T_100124/CITE.yaml`): W. Brandal, *Commutative Rings whose Finitely Generated
Modules Decompose*, LNM 723 (1979), Introduction (summary of Section 4), p. 7; Theorem 4.2 and
Proposition 4.3 there.

**Statement vs entry.**  Same.  `⟹` is Gill's theorem (`isAlmostMaximalValuation_of_isFGCRing`,
`DartLean/Slop/Valuation/GillLocalFGC.lean`); `⟸` is Kaplansky's theorem (`T_505`, which needs no locality). -/

variable {R : Type u} [Ring R]

/-- **T_100124**: *local ⟹ (FGC ⟺ almost maximal valuation ring)*. -/
@[dart_ring_theorem]
theorem T_100124 :
    P_23 R ∧ P_168 R ↔ P_23 R ∧ P_165 R :=
  and_congr_right_iff.mpr fun hc0 => by
  revert hc0
  intro hloc
  refine ⟨fun ⟨hcomm, hfgc⟩ => ?_, T_505⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsLocalRing R := hloc
  exact isAlmostMaximalValuation_of_isFGCRing hfgc

end DartLean
