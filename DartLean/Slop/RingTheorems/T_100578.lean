module

public import DartLean.Slop.Valuation.FGCHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100578` — a co-Hopfian FGC ring is a maximal ring

An FGC ring is commutative, so the side of "co-Hopfian" is immaterial.

**Citation.**  None: a search of DaRT's publications and of the held FGC literature (Brandal
LNM 723, Vámos 1977, Klatt–Levy 1969) found no statement of this rule.  It is this project's
proof on top of W. Brandal, *Commutative Rings whose Finitely Generated Modules Decompose*,
LNM 723 (1979), Main Theorem 9.1.

**Proof** (`FGCHelpers.isLinearlyCompact_of_isFGCRing_of_P_83`).  By Brandal 9.1
(`IsFGCRing.factor_induction`) `R` is a finite product of almost
maximal valuation rings, almost maximal Bézout domains and torch rings.  Co-Hopfian ("every
regular element is a unit") passes to each factor `Rᵢ`: if `x` is regular in `R₁` then
`(x, 1, …, 1)` is regular, hence a unit.  A co-Hopfian domain is a field.  An almost maximal
valuation ring that is not a domain is maximal (`T_100118_gen`).  A torch ring is a ?-ring
(`T_539`), and a ?-ring has a regular non-unit — an element of a second maximal ideal outside the
support of its uniserial minimal prime (`T_100501`) — so no factor is a torch ring.  A finite
product of linearly compact rings is linearly compact.

**Sharpness.**  FGC cannot weaken to Bézout (an infinite product of fields is co-Hopfian and
Bézout but not linearly compact); co-Hopfian cannot be dropped (`ℤ_(p)`, `ℤ`). -/

variable {R : Type u} [Ring R]

/-- **T_100578** (`2:83 ∧ 0:168 ⟹ 0:171`): *co-Hopfian ∧ FGC ⟹ maximal ring.* -/
@[dart_ring_theorem]
theorem T_100578 : P_83.left R ∧ P_168 R → P_171 R := by
  rintro ⟨h83, hcomm, hfgc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hcomm, (p170_left_iff_isLinearlyCompact R).mpr
    (FGCHelpers.isLinearlyCompact_of_isFGCRing_of_P_83 hfgc h83)⟩

/-- **T_100578, mirror** (`3:83 ∧ 0:168 ⟹ 0:171`). -/
theorem T_100578_right : P_83.right R ∧ P_168 R → P_171 R := by
  rintro ⟨h83, h168⟩
  have hcomm : IsMulCommutative R := h168.fst
  exact T_100578 ⟨(RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr h83, h168⟩

end DartLean
