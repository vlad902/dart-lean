module

public import DartLean.Slop.Rings.R_70.Def
public import DartLean.Slop.Matrix.MatrixUnitRefutations
public import DartLean.Slop.Matrix.AbstractMatrixUnitRefutations

@[expose] public section

namespace DartLean

open MatrixUnits

/-! # `RING_000070` carries all the `ω × ω` matrix units

DART's `RING_000070` is the subring of `CF_ℕ(ℚ) = End_ℚ(ℚ^{(ℕ)})` of matrices that are Toeplitz
from some row on.  A matrix unit `E_{pq}` has a single nonzero entry, so *every* row from row
`p + 1` on is zero: the Toeplitz condition `a_{i+1,j+1} = a_{i,j}` for `i ≥ p + 1` reads `0 = 0`.
Hence `R_70` contains all the matrix units, which is what both the failure of a polynomial
identity (`P_51`) and the failure of Armendariz (`P_155`) need. -/

/-- Below row `p`, the matrix unit `E_{pq}` has no nonzero entries. -/
theorem entry_70_mu_eq_zero (p q a b : ℕ) (h : p < a) : entry_70 (mu p q) a b = 0 := by
  change (mu p q) (e_70 b) a = 0
  rw [e_70, mu_apply_single]
  split
  · rw [Finsupp.single_apply]
    exact ite_eq_right fun h' => absurd h' (by omega)
  · rfl

/-- Every matrix unit has an (identically zero) Toeplitz tail, hence lies in `R_70`. -/
theorem toeplitz_70_mu (p q : ℕ) : Toeplitz_70 (mu p q) :=
  ⟨p + 1, fun i j hi => by
    rw [entry_70_mu_eq_zero p q (i + 1) (j + 1) (by omega),
      entry_70_mu_eq_zero p q i j (by omega)]⟩

/-! ### The matrix units as elements of `R_70` itself

`R_70` is a subring of `CF_ℕ(ℚ)` that contains every matrix unit, so it carries the `ω × ω`
system natively; no ring hom and no injectivity hypothesis is needed for the refutations that
consume it (`AbstractMatrixUnits`). -/

/-- The matrix unit `E_{ij}`, as an element of `R_70`. -/
noncomputable def R_70.matrixUnit (i j : ℕ) : R_70 := ⟨MatrixUnits.mu i j, toeplitz_70_mu i j⟩

theorem R_70.matrixUnit_mul (i j k l : ℕ) :
    R_70.matrixUnit i j * R_70.matrixUnit k l = if j = k then R_70.matrixUnit i l else 0 := by
  classical
  by_cases h : j = k
  · rw [ite_eq_left h]
    refine Subtype.ext ?_
    change MatrixUnits.mu i j * MatrixUnits.mu k l = MatrixUnits.mu i l
    rw [MatrixUnits.mu_mul, ite_eq_left h]
  · rw [ite_eq_right h]
    refine Subtype.ext ?_
    change MatrixUnits.mu i j * MatrixUnits.mu k l = 0
    rw [MatrixUnits.mu_mul, ite_eq_right h]

theorem R_70.matrixUnit_ne_zero (i j : ℕ) : R_70.matrixUnit i j ≠ 0 := fun h =>
  MatrixUnits.mu_ne_zero i j (congrArg Subtype.val h)

theorem R_70.upperMatrixUnits : AbstractMatrixUnits.UpperMatrixUnits R_70 R_70.matrixUnit :=
  ⟨fun i j k l _ _ => R_70.matrixUnit_mul i j k l, fun i j _ => R_70.matrixUnit_ne_zero i j⟩

end DartLean
