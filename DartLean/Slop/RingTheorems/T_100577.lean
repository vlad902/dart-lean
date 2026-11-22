module

public import DartLean.Slop.Valuation.FGCHelpers
public import DartLean.Slop.RingTheorems.T_100173

@[expose] public section

universe u

namespace DartLean

/-! # `T_100577` — a Bézout almost maximal ring is FGC

Since an almost maximal ring is commutative, the side of "Bézout" is immaterial.

**Citation** (`T_100577/CITE.yaml`): W. Brandal, *Commutative Rings whose Finitely Generated
Modules Decompose*, LNM 723 (1979), Theorem 5.2 (an almost maximal Bézout domain is FGC),
Theorem 1.6 (Zelinsky: a maximal ring is a finite product of local maximal rings) and Main
Theorem 9.1 `⟸` (maximal valuation rings are FGC, and so are finite products of FGC rings).

**Proof.**
* *`R` a domain*: `R` is an almost maximal Bézout domain, FGC by `T_100173` (Brandal 5.2).
* *`R` not a domain*: `R` is a maximal ring (`T_100118_gen`).  Linear compactness makes `R`
  semiperfect, so `R ≅ ∏ R ⧸ (1 - εᵢ)` with each factor local (Zelinsky, Brandal 1.6).  Each
  factor is a local Bézout ring, hence a chain ring (`T_414`), and linearly compact, hence a
  maximal valuation ring, hence FGC (Kaplansky/Gill, Brandal 4.2); a finite product of FGC rings is
  FGC (`FGCHelpers.isFGCRing_of_isLinearlyCompact_of_isBezout`).

**Sharpness.**  Bézout cannot be dropped (a Dedekind domain that is not a PID is almost maximal
but not Bézout, hence not FGC), and almost maximal cannot be dropped (a Bézout domain that is not
`h`-local).  There is no converse: a torch ring is FGC but not almost maximal (`T_100500`). -/

variable {R : Type u} [Ring R]

/-- **T_100577** (`2:67 ∧ 0:174 ⟹ 0:168`): *Bézout ∧ almost maximal ring ⟹ FGC.* -/
@[dart_ring_theorem]
theorem T_100577 : P_67.left R ∧ P_174 R → P_168 R := by
  rintro ⟨hbez, h174⟩
  have hcomm : IsMulCommutative R := h174.fst
  by_cases hdom : P_8 R
  · exact ((and_congr_right_iff.mp T_100173 hdom)).mpr
      ⟨h174, hbez, (RingProperty.left_iff_right_of_isMulCommutative hcomm).mp hbez⟩
  · obtain ⟨_, hlc⟩ := T_100118 ⟨h174, hdom⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have : IsBezout R := hbez
    exact ⟨hcomm, FGCHelpers.isFGCRing_of_isLinearlyCompact_of_isBezout
      ((p170_left_iff_isLinearlyCompact R).mp hlc)⟩

/-- **T_100577, mirror** (`3:67 ∧ 0:174 ⟹ 0:168`). -/
theorem T_100577_right : P_67.right R ∧ P_174 R → P_168 R := by
  rintro ⟨hbez, h174⟩
  have hcomm : IsMulCommutative R := h174.fst
  exact T_100577 ⟨(RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hbez, h174⟩

end DartLean
