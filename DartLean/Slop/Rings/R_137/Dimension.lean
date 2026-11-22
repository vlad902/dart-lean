module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_137.Def

@[expose] public section

open Cardinal

namespace DartLean

/-- `#K ≤ #k`: `x ↦ xᵖ` maps `K` injectively into `k`. -/
theorem R_137.mk_K_le (prm : R_137.Param.{u}) : #prm.K ≤ #prm.k := by
  refine mk_le_of_injective (f := fun x : prm.K => (prm.pow_mem x).choose) fun x y h => ?_
  have hx := (prm.pow_mem x).choose_spec
  have hy := (prm.pow_mem y).choose_spec
  simp only at h
  rw [h] at hx
  have : CharP prm.K prm.p := charP_of_injective_algebraMap (algebraMap prm.k prm.K).injective prm.p
  exact frobenius_inj prm.K prm.p (by rw [frobenius_def, frobenius_def]; exact hx.symm.trans hy)

/-- **`RING_000137` has cardinality `#k ^ ℵ₀`** (`DIM_000003`).  `R_137` is the subring of
`K⟦x⟧` of series whose coefficients generate a finite extension of `k`; it lies in `K⟦x⟧` and
contains `k⟦x⟧`, and `#K = #k` since `Kᵖ ⊆ k`. -/
@[dart_ring_fact]
theorem R_137_card_eq (prm : R_137.Param.{u}) : Cardinal.mk (R_137 prm) = (#prm.k) ^ ℵ₀ := by
  change #↥(coeffFiniteSubring (K := R_137K prm) (R_137k prm)) = _
  exact CardFam.mk_coeffFiniteSubring (R_137.mk_K_le prm)

end DartLean
