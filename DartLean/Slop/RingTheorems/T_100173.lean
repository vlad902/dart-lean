module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Valuation.FGCWaist
public import DartLean.Slop.RingTheorems.T_503
public import DartLean.Slop.RingTheorems.T_516

@[expose] public section

universe u

namespace DartLean

/-! # `T_100173` — a domain is FGC iff it is an almost maximal Bézout ring

**Citation** (`T_100173/CITE.yaml`): W. Brandal, *Commutative Rings whose Finitely Generated
Modules Decompose*, LNM 723 (1979), Introduction, p. 6 (cf. Theorem 9.4).

**Statement vs entry.**  Same.  `⟹`: FGC ⟹ Bézout is `T_516`; an FGC domain has every proper
quotient linearly compact (`IsFGCRing.isLinearlyCompact_quotient_of_isDomain`, Brandal 2.9 + Gill),
which is `P_174`.  `⟸`: domain + `P_174` is `P_169`, and `T_503` (almost maximal Bézout domain ⟹
FGC) applies. -/

variable {R : Type u} [Ring R]

/-- **T_100173**: *domain ⟹ (FGC ⟺ almost maximal ring ∧ Bézout (both sides))*. -/
@[dart_ring_theorem]
theorem T_100173 :
    P_8 R ∧ P_168 R ↔ P_8 R ∧ (P_174 R ∧ P_67.left R ∧ P_67.right R) :=
  and_congr_right_iff.mpr fun hc0 => by
  revert hc0
  intro hdom
  have _ : IsDomain R := hdom
  constructor
  · intro h168
    refine ⟨?_, T_516 h168⟩
    obtain ⟨hcomm, hfgc⟩ := h168
    refine ⟨hcomm, fun I hI => ?_⟩
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
    exact ⟨⟨⟨mul_comm⟩⟩, (p170_left_iff_isLinearlyCompact _).mpr
      (IsFGCRing.isLinearlyCompact_quotient_of_isDomain hfgc hI)⟩
  · rintro ⟨⟨hcomm, h174⟩, hbez, -⟩
    exact T_503 ⟨⟨hcomm, hdom, hcomm, h174⟩, Or.inl ⟨hdom, hbez⟩⟩

end DartLean
