module

public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric

@[expose] public section

universe u

namespace DartLean

/-! # `T_100457` — infinite weak global dimension forces infinite global dimension on both sides

**Citation** (`T_100457/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, Springer GTM 189
(1999), **Theorem (5.58), p. 184**: `r.wd(R) ≤ min{r.gl.dim R, l.gl.dim R}`, together with
**Theorem (5.63), p. 185** (`r.wd(R) = l.wd(R)` for every ring).

**Statement vs entry:** as proposed.  The underlying inequalities
`weakGlobalDim R ≤ globalDimension R` and `weakGlobalDim R ≤ globalDimension Rᵐᵒᵖ`
(`weakGlobalDim_le_globalDimension`, `weakGlobalDim_le_globalDimension_op`) hold for every
value, but DaRT cannot express an inequality, so only the `∞` instance is a rule.

**Proof.** The left side is `weakGlobalDim_le_globalDimension` (flat dimension ≤ projective
dimension).  The right side uses the left–right symmetry of the weak global dimension,
`weakGlobalDim_op_eq_weakGlobalDim` (`DartLean/Slop/Dimension/WeakGlobalDimSymmetric.lean`, proved via
character modules without `Tor`). -/

variable {R : Type u} [Ring R]

/-- **T_100457**: weak global dimension `∞` ⟹ left and right global dimension `∞`. -/
@[dart_ring_theorem]
theorem T_100457 (h : weakGlobalDim R = ⊤) :
    globalDimension.{u} R = ⊤ ∧ globalDimension.{u} Rᵐᵒᵖ = ⊤ :=
  ⟨top_le_iff.mp (h ▸ weakGlobalDim_le_globalDimension R),
    top_le_iff.mp (h ▸ weakGlobalDim_le_globalDimension_op R)⟩

end DartLean
