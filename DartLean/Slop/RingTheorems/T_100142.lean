module

public import DartLean.Slop.Injectivity.IkedaDuality
public import DartLean.Slop.RingTheorems.T_80

@[expose] public section

universe u

namespace DartLean

/-! # `T_100142` — QF ⟺ two-sided Artinian ∧ two-sided P-injective (Ikeda)

**Citation** (`T_100142/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 2.30 (Ikeda), p. 49: a ring is QF iff it is left
and right Artinian and left and right mininjective.

**Statement vs entry.**  Same as the entry.  N&Y's two-sided *mininjectivity* (not a DaRT
property) is replaced by the stronger two-sided P-injectivity (`P_95`), which makes `⟸` weaker
than N&Y's statement; the proof below in fact only uses P-injectivity on the elements `t y`
arising in `rAnn_wcovBy`/`lAnn_wcovBy`.

Proof.  `⟹`: QF is two-sided Artinian (`T_80`) and two-sided self-injective, hence two-sided
P-injective (`pInjective_of_injective`).  `⟸`: Ikeda's length count
(`isLeftDualRing_of_pInjective`, `isRightDualRing_of_pInjective` in
`DartLean/Slop/Injectivity/IkedaDuality.lean`) makes `R` dual on both sides, and `T_80` finishes. -/

variable {R : Type u} [Ring R]

/-- **T_100142** (DaRT `variety: 1`): *quasi-Frobenius ⟺ Artinian on both sides ∧ principally
injective on both sides*. -/
@[dart_ring_theorem]
theorem T_100142 : P_19 R ↔ (P_63.left R ∧ P_63.right R) ∧ (P_95.left R ∧ P_95.right R) := by
  constructor
  · intro h
    refine ⟨(T_80.mp h).1, pInjective_of_injective h.2, ?_⟩
    exact pInjective_of_injective (R := Rᵐᵒᵖ) (P_19.symmetric h).2
  · rintro ⟨⟨hl, hr⟩, hp, hpr⟩
    have : IsArtinianRing R := hl
    have : IsArtinianRing Rᵐᵒᵖ := hr
    refine T_80.mpr ⟨⟨hl, hr⟩, ?_, ?_⟩
    · exact isLeftDualRing_iff.mpr (isLeftDualRing_of_pInjective hp hpr)
    · exact isRightDualRing_iff.mpr (isRightDualRing_of_pInjective hp hpr)

end DartLean
