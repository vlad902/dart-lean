module

public import DartLean.Slop.Valuation.DVRRefutations
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100495` — a co-Hopfian ring (on either side) is not a DVR

**Citation:** H. Matsumura, *Commutative Ring Theory*, §11, Theorem 11.1 and its proof
(`T_100495/CITE.yaml`): a DVR is a principal ideal domain whose maximal ideal is `tR` for a
uniformising element `t` (nonzero, not a unit).

**Strengthening.** DaRT's row has co-Hopfian on both sides (side `1`); one side suffices (side
`4`).  The proof only uses "commutative domain with a nonzero non-unit". -/

variable {R : Type u} [Ring R]

/-- **T_100495** (DaRT side codes `4 ⟹ ¬0`): a left or right co-Hopfian ring is not a DVR. -/
@[dart_ring_theorem]
theorem T_100495 : P_83.left R ∨ P_83.right R → ¬ P_160 R := by
  intro h h160
  obtain ⟨hc, hdom, ϖ, hϖ0, hϖu, -⟩ := DVRRef.of_P_160 h160
  have hl : P_83.left R := h.elim id (RingProperty.left_iff_right_of_isMulCommutative hc).mpr
  exact hϖu (hl ϖ fun y hy => (hdom y ϖ hy).resolve_right hϖ0)

end DartLean
