module

public import DartLean.Slop.Rings.R_107.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

open Cardinal Filter

namespace DartLean

/-- `ℝ^ℕ/U` has cardinality the continuum: it is a quotient of `ℕ → ℝ`, whose cardinality is
`𝔠 ^ ℵ₀ = 𝔠`, giving the upper bound; the lower bound comes from the (injective) diagonal
embedding `ℝ ↪ ℝ^ℕ/U`. -/
@[dart_ring_fact]
theorem R_107_card_eq (prm : R_107.Param) : Cardinal.mk (R_107 prm) = Cardinal.continuum := by
  dsimp [R_107]
  apply le_antisymm
  · calc Cardinal.mk (Filter.Germ (prm.U : Filter ℕ) ℝ) ≤ Cardinal.mk (ℕ → ℝ) :=
          Cardinal.mk_quotient_le
      _ = Cardinal.continuum := by
          rw [Cardinal.mk_arrow, Cardinal.mk_real]
          simp [Cardinal.continuum_power_aleph0]
  · have : Cardinal.mk ℝ ≤ Cardinal.mk (Filter.Germ (prm.U : Filter ℕ) ℝ) :=
      Cardinal.mk_le_of_injective (f := fun x : ℝ => (x : Filter.Germ (prm.U : Filter ℕ) ℝ))
        (fun x y h => Filter.Germ.const_inj.mp h)
    rwa [Cardinal.mk_real] at this

@[dart_ring_fact]
theorem R_107_krullDim_eq (prm : R_107.Param) : ringClassicalKrullDim (R_107 prm) = 0 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (ringKrullDim_eq_zero_of_field _)

end DartLean
