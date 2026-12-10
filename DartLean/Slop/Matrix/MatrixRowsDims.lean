module

public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import DartLean.Slop.ChainConditions.UdimRingEquiv
public import Mathlib.RingTheory.Length

@[expose] public section

/-! # Composition length and uniform dimension of `Mₙ(R)` on the left

Both are read off the lattice of left ideals, which `MatrixRows.orderIso` identifies with the
lattice of `R`-submodules of the row space `Rⁿ`:

* `MatrixRows.length_matrix` — `length(Mₙ(R)) = n · length(R)` (left modules over themselves);
* `MatrixRows.udim_matrix` — `udim(Mₙ(R)) = n · udim(R)` when `R` has finite left uniform
  dimension.
-/

namespace DartLean

namespace MatrixRows

variable (R : Type*) [Ring R]

/-- **Left composition length of `Mₙ(R)`** is `n` times that of `R`. -/
theorem length_matrix (n : ℕ) :
    Module.length (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) =
      n * Module.length R R := by
  rw [Module.length_eq_height, ← Order.height_orderIso (orderIso (R := R) (n := Fin n)) ⊤,
    OrderIso.map_top, ← Module.length_eq_height, Module.length_pi_of_fintype]
  simp

/-- **Left uniform dimension of `Mₙ(R)`** is `n` times that of `R` (finite case). -/
theorem udim_matrix (h : HasFiniteUniformDimension R R) (n : ℕ) :
    udim (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) = n * udim R R := by
  rw [udim_def, ← udimIn_orderIso (orderIso (R := R) (n := Fin n)) ⊤, OrderIso.map_top,
    ← udim_def, udim_pi_fin h n]

end MatrixRows

end DartLean
