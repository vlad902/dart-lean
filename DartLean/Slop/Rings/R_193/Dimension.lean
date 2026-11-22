module

public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_193.P_generated
public import DartLean.Slop.RingTheorems.T_408
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Framework.CountabilityTools

/-! # Krull dimension of `Int(ℤ)`

`R_193_ringKrullDim_eq : ringKrullDim Int(ℤ) = 2`, Cahen–Chabert §V.1 fiber argument.
-/

@[expose] public section

open Polynomial

namespace DartLean

/-- **DART `RING_000193`, `DIM_000001`**: `Int(ℤ)` has Krull dimension `2`
(Cahen–Chabert, *Integer-Valued Polynomials*, Remark VI.1.8(i)). -/
@[dart_ring_fact]
theorem R_193_krullDim_eq : ringClassicalKrullDim R_193 = 2 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (le_antisymm R_193.R_193_ringKrullDim_le R_193.R_193_two_le_ringKrullDim)

/-- **`#R_193 = ℵ₀`** (DART `DIM_000003`): a subring of the countable `ℚ[X]`, infinite since it surjects onto `ℤ` by evaluation. -/
@[dart_ring_fact]
theorem R_193_card_eq : Cardinal.mk R_193 = Cardinal.aleph0 := by
  have : Countable R_193 := inferInstanceAs (Countable (R_193 : Subring (Polynomial ℚ)))
  have : Infinite R_193 := Infinite.of_surjective (evalInt 0) (evalInt_surjective 0)
  exact Cardinal.mk_eq_aleph0 R_193

/-- DART `DIM_000004` (left) for `RING_000193`: **`2`**.  `Int(ℤ)` is a countable Prüfer domain,
hence semihereditary (`T_408`), so `gl.dim ≤ 2`; it is not Noetherian, hence not Dedekind, hence
not hereditary (`gl.dim ≥ 2`). -/
@[dart_ring_fact]
theorem R_193_globalDimension_eq : globalDimension.{0} R_193 = 2 := by
  have : Countable R_193 := Cardinal.mk_le_aleph0_iff.mp R_193_card_eq.le
  have hc : IsMulCommutative R_193 := inferInstance
  have h71 : P_71.left R_193 :=
    (T_408.mp ⟨P_112_R_193, hc⟩).2.2.elim id
      (RingProperty.left_iff_right_of_isMulCommutative hc).mpr
  exact globalDimension_eq_two_of_countable_of_not_P_111 h71
    (not_P_111_of_not_P_64_left not_P_64_left_R_193)

end DartLean
