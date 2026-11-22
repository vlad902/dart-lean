module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric

@[expose] public section

universe u

namespace DartLean

/-! # `T_100462` — one-sided Auslander: left Noetherian ⟹ left gl.dim = weak gl.dim

**Citation** (`T_100462/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, Springer GTM 189
(1999), **Theorem (5.59), p. 184** (due to M. Auslander, *On the dimension of modules and
algebras III: Global dimension*, Nagoya Math. J. **9** (1955) 67–77): for a right Noetherian ring
`r.gl.dim R = r.wd(R)`; with **Theorem (5.63), p. 185** (`r.wd(R) = l.wd(R)`).

**Statement vs entry:** strengthened to an equality (`LOG_2.yaml` records the converse
direction).

**Proof.** `globalDimension_eq_weakGlobalDim` (left side); the mirror applies it to `Rᵐᵒᵖ` and
uses `weakGlobalDim_op_eq_weakGlobalDim` (`DartLean/Slop/Dimension/WeakGlobalDimSymmetric.lean`). -/

variable {R : Type u} [Ring R]

/-- **T_100462** (left): a left Noetherian ring has weak global dimension equal to its left global
dimension. -/
@[dart_ring_theorem]
theorem T_100462 : P_64.left R → weakGlobalDim R = globalDimension.{u} R := fun hN => by
  have : IsNoetherianRing R := hN
  exact (globalDimension_eq_weakGlobalDim R).symm

/-- **T_100462** (mirror): a right Noetherian ring has weak global dimension equal to its right global
dimension. -/
theorem T_100462_right (hN : P_64.right R) : weakGlobalDim R = globalDimension.{u} Rᵐᵒᵖ := by
  have : IsNoetherianRing Rᵐᵒᵖ := hN
  rw [globalDimension_eq_weakGlobalDim Rᵐᵒᵖ, weakGlobalDim_op_eq_weakGlobalDim]

end DartLean
