module

public import DartLean.Slop.Rings.R_205.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_205.Generators
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

/-! # Dimensions of `RING_000205`

DaRT records `DIM_000001 = 0`, `DIM_000004 = 0` (both sides) and `DIM_000005 = 0`. All three are
derived by DaRT's logic from `R_205` being a division ring.  `DIM_000003` (cardinality, not recorded
by DaRT) is `max ℵ₀ #F`. -/

namespace DartLean

universe u

section Cardinality

open Cardinal
open scoped nonZeroDivisors

/-- **`RING_000205` has cardinality `max ℵ₀ #F`** (`DIM_000003`).  `L` is the field of fractions
of `E[t; α, δ]` (as a set `ℕ →₀ E`), `E = 𝔘(F⟨x_{ij}⟩)` is a universal localization of a free
algebra on countably many generators, so `#L ≤ max ℵ₀ #F`; conversely the free algebra
`F⟨a, b₀, b₁, …⟩`, of cardinality `max ℵ₀ #F`, embeds in `L` (`R_205.toL_injective`). -/
@[dart_ring_fact]
theorem R_205_card_eq (prm : R_205.Param.{u}) : Cardinal.mk (R_205 prm) = max ℵ₀ (#prm.F) := by
  have hC : #(R_205.C prm.F) ≤ max ℵ₀ #prm.F := by
    refine (FreeAlgebra.cardinalMk_le_max_lift _ _).trans ?_
    simp only [mk_prod, mk_nat, lift_aleph0, aleph0_mul_aleph0, lift_uzero]
    exact max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hE : #(R_205.E prm.F) ≤ max ℵ₀ #prm.F :=
    (CardFam.mk_univLoc_le _).trans (max_le (le_max_left _ _) hC)
  refine le_antisymm ?_ ?_
  · change #(OreLocalization (R_205.P prm.F)⁰ (R_205.P prm.F))ᵐᵒᵖ ≤ _
    rw [MulOpposite.opEquiv.symm.cardinal_eq]
    refine (OreLocalization.cardinalMk_le _).trans ?_
    change #(ℕ →₀ (R_205.E prm.F)ᵐᵒᵖ) ≤ _
    refine (CardFam.mk_finsupp_countable_le ℕ _).trans (max_le (le_max_left _ _) ?_)
    rw [← MulOpposite.opEquiv.cardinal_eq]
    exact hE
  · refine le_of_eq_of_le ?_ (mk_le_of_injective (R_205.toL_injective prm.F))
    change max ℵ₀ #prm.F = #(FreeAlgebra prm.F (Option ℕ))
    rw [FreeAlgebra.cardinalMk_eq_max_lift]
    simp [max_comm]

end Cardinality

end DartLean
