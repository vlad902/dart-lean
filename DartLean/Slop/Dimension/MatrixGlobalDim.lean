module

public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import TauCeti.RingTheory.Morita.GlobalDimension

@[expose] public section

/-! # Global dimension of matrix rings

`gl.dim Mₙ(R) = gl.dim R` on each side (Morita invariance, specialised to matrix rings).

* `globalDimension_matrix` / `globalDimension_matrix_op` — the left / right global dimension of
  `Matrix ι ι R` is that of `R` (TauCeti's `globalDimension_matrix`).
* `weakGlobalDim_matrix_of_isNoetherianRing` — for a left Noetherian `R`, the weak global dimension
  of `Matrix ι ι R` is the global dimension of `R` (`globalDimension_eq_weakGlobalDim`).
-/

universe u

namespace DartLean

section Matrix

variable (R : Type u) [Ring R] (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The left global dimension of `Mₙ(R)` is that of `R`** (Morita invariance). -/
theorem globalDimension_matrix :
    globalDimension.{u} (Matrix ι ι R) = globalDimension.{u} R := by
  rw [← tauCeti_globalDimension_eq, ← tauCeti_globalDimension_eq]
  exact TauCeti.globalDimension_matrix ι

/-- **The right global dimension of `Mₙ(R)` is that of `R`**: `Mₙ(R)ᵐᵒᵖ ≅ Mₙ(Rᵐᵒᵖ)`. -/
theorem globalDimension_matrix_op :
    globalDimension.{u} (Matrix ι ι R)ᵐᵒᵖ = globalDimension.{u} Rᵐᵒᵖ := by
  rw [← globalDimension_eq_of_ringEquiv (RingEquiv.mopMatrix (m := ι) (α := R)),
    globalDimension_matrix]

/-- **Weak global dimension of `Mₙ(R)` for a left Noetherian `R`**: both equal `gl.dim R`. -/
theorem weakGlobalDim_matrix_of_isNoetherianRing [IsNoetherianRing R] :
    weakGlobalDim (Matrix ι ι R) = globalDimension.{u} R := by
  rw [← globalDimension_eq_weakGlobalDim, globalDimension_matrix]

end Matrix

end DartLean
