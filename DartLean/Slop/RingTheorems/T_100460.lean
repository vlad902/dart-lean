module

public import DartLean.Slop.RingTheorems.T_100462
public import DartLean.RingProperties.P_70.Def
import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

universe u

namespace DartLean

/-! # `T_100460` — left Noetherian, right gl.dim 2, not left hereditary ⟹ left gl.dim = wgd = 2

**Citation** (`T_100460/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, Springer GTM 189
(1999), **Theorem (5.59), p. 184**, with **Theorem (5.63), p. 185**: for a one-sided Noetherian
ring, that side's global dimension equals the weak dimension and is at most the other side's
global dimension (M. Auslander, *On the dimension of modules and algebras III: Global
dimension*, Nagoya Math. J. **9** (1955) 67–77, Corollary 5).

**Statement vs entry:** strengthened: the hypothesis "right global dimension `2`" is weakened to
"right global dimension `≤ 2`" (it then follows that it equals 2).

**Proof.** `l.gl.dim ≤ r.gl.dim ≤ 2` (`globalDimension_le_globalDimension_op`), `l.gl.dim ≥ 2`
since a non-projective left ideal exists (`two_le_globalDimension_of_not_P_70_left`), and
`wgd = l.gl.dim` (`T_100462`).  The mirror applies this to `Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R]

/-- **T_100460** (left): a left Noetherian ring that is not left hereditary and has right global
dimension `≤ 2` has left global dimension `2` and weak global dimension `2`. -/
theorem T_100460_left (hN : P_64.left R) (h2 : globalDimension.{u} Rᵐᵒᵖ ≤ 2)
    (h70 : ¬ P_70.left R) : globalDimension.{u} R = 2 ∧ weakGlobalDim R = 2 := by
  have : IsNoetherianRing R := hN
  have hgl : globalDimension.{u} R = 2 :=
    le_antisymm ((globalDimension_le_globalDimension_op R).trans h2)
      (two_le_globalDimension_of_not_P_70_left h70)
  exact ⟨hgl, (T_100462 hN).trans hgl⟩

/-- **T_100460** (mirror): a right Noetherian ring that is not right hereditary and has left global
dimension `≤ 2` has right global dimension `2` and weak global dimension `2`. -/
theorem T_100460_right (hN : P_64.right R) (h2 : globalDimension.{u} R ≤ 2)
    (h70 : ¬ P_70.right R) : globalDimension.{u} Rᵐᵒᵖ = 2 ∧ weakGlobalDim R = 2 := by
  have h := T_100460_left (R := Rᵐᵒᵖ) hN
    ((globalDimension_eq_of_ringEquiv (RingEquiv.opOp R).symm).le.trans h2) h70
  exact ⟨h.1, (weakGlobalDim_op_eq_weakGlobalDim R).symm.trans h.2⟩

/-- **T_100460** (`T_100460/LOG.yaml`), the row's exact value `2` of `T_100460_left`. -/
@[dart_ring_theorem]
theorem T_100460 :
    P_64.left R ∧ globalDimension.{u} Rᵐᵒᵖ = 2 ∧ ¬ P_70.left R →
      globalDimension.{u} R = 2 ∧ weakGlobalDim R = 2 := fun ⟨hN, h2, h⟩ =>
  T_100460_left hN h2.le h

end DartLean
