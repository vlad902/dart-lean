module

public import DartLean.Slop.Rings.R_85.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.ChainConditions.UniformDimensionSimple
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

open Cardinal

namespace DartLean

/-- `ℚ_[2]` has cardinality the continuum: as a quotient of Cauchy sequences valued in `ℚ` it has
size at most `𝔠`, and as a complete nontrivially normed field it has size at least `𝔠`. -/
@[dart_ring_fact]
theorem R_85_card_eq : Cardinal.mk R_85 = Cardinal.continuum := by
  dsimp [R_85]
  apply le_antisymm
  · calc Cardinal.mk (Padic 2) ≤ Cardinal.mk (PadicSeq 2) := Cardinal.mk_quotient_le
      _ ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_subtype_le _
      _ = Cardinal.continuum := by
          rw [Cardinal.mk_arrow]
          simp [Cardinal.aleph0_power_aleph0]
  · exact continuum_le_cardinal_of_nontriviallyNormedField (Padic 2)

end DartLean
