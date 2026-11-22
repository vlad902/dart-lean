module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.CSContinuous.CSSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100727` — commutative ∧ almost maximal ∧ CS ⟹ simple-injective

**Proof** (this project's own assembly; a search of DaRT's publications and the literature found
no source stating the rule).  If the socle is `0`, `R` is simple-injective vacuously.  Otherwise
take a simple ideal `S`: `S` (Artinian) and `R ⧸ S` (almost maximality) are linearly compact, so
`R` is linearly compact (Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. 75 (1953)
79–90, extension lemma).  For `f : T → R` with simple image, CS gives `R = D ⊕ D'` with the image
essential in `D`, and `A = R ⧸ D'` is a linearly compact ring with a monolith, i.e. subdirectly
irreducible; such a ring is self-injective (W. Xue, *Rings with Morita Duality*, LNM 1523 (1992),
Prop 6.7, after P. N. Ánh, formalized as `LinearCompactSubdirect.injective_of_P_170_of_P_178`).
`f` then descends to `A` and extends as in T_100726.  No product decomposition of maximal rings and
no Morita duality are needed.  See `DartLean/Slop/CSContinuous/CSSimpleInjectiveHelpers.lean`. -/

variable {R : Type u} [Ring R]

/-- **T_100727** (side codes `0:1 ∧ 2:110 ∧ 0:174 ⟹ 2:107`): *commutative ∧ CS ∧ almost maximal ring
⟹ simple-injective.* -/
@[dart_ring_theorem]
theorem T_100727 : P_1 R ∧ P_110.left R ∧ P_174 R → P_107.left R := by
  rintro ⟨-, hCS, hcomm, h174⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact CSSimpleInjective.P_107_left_of_almostMaximal h174 hCS

/-- **T_100727, mirror** (`0:1 ∧ 3:110 ∧ 0:174 ⟹ 3:107`). -/
theorem T_100727_right : P_1 R ∧ P_110.right R ∧ P_174 R → P_107.right R := by
  rintro ⟨h1, hCS, h174⟩
  have hc : IsMulCommutative R := h1
  exact RingProperty.right_of_isMulCommutative hc (T_100727 ⟨h1,
    (RingProperty.left_iff_right_of_isMulCommutative hc).mpr hCS, h174⟩)

end DartLean
