module

public import DartLean.Slop.Rings.R_124.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_124.GlobalDim
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv

@[expose] public section

namespace DartLean

/-- **`dim R_124 = 2`** (DART `DIM_000001`): `0 ⊊ ker(X^{(a,b)} ↦ T^a) ⊊ 𝔪` from below, and
`dim ≤ trdeg_{F₂} = 2` from above (`R_124.Core.ringKrullDim_eq_two`). -/
@[dart_ring_fact]
theorem R_124_krullDim_eq : ringClassicalKrullDim R_124 = 2 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (R_124.Core.ringKrullDim_eq_two)

@[dart_ring_fact]
theorem R_124_krullDim_op_eq : ringClassicalKrullDim R_124ᵐᵒᵖ = 2 := by
  rw [ringClassicalKrullDim_op]
  exact R_124_krullDim_eq

section
open CategoryTheory
/-- **`gl.dim R_124 = 3`** (`DIM_000004`, left; the ring is commutative). -/
@[dart_ring_fact]
theorem R_124_globalDimension_eq : globalDimension.{0} R_124 = 3 := by
  have : Countable R_124 := P_149_R_124
  have hle : globalDimension.{0} R_124 ≤ 3 :=
    CountableWeakGlobalDimTwo.globalDimension_le_three_of_countable_of_weakGlobalDim_le_two
      R124GlDim.weakGlobalDim_le_two
  have hnle := R124GlDim.not_globalDimension_le_two
  induction h : globalDimension.{0} R_124 using WithBot.recBotCoe with
  | bot => rw [h] at hnle; exact absurd bot_le hnle
  | coe w =>
    rw [h] at hle hnle
    induction w using ENat.recTopCoe with
    | top => exact absurd hle (by decide)
    | coe n =>
      have h3c : ((n : ℕ) : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) := hle
      have h3 : n ≤ 3 := by exact_mod_cast h3c
      have h2 : ¬ n ≤ 2 := fun h' ↦ hnle (by
        have : ((n : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h'
        exact this)
      have : n = 3 := by omega
      subst this
      rfl
end

section
open CategoryTheory
/-- **`r.gl.dim R_124 = 3`** (`R_124` is commutative). -/
@[dart_ring_fact]
theorem R_124_globalDimension_op_eq : globalDimension.{0} R_124ᵐᵒᵖ = 3 := by
  rw [← globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R_124), R_124_globalDimension_eq]
end

section
open CategoryTheory
/-- **`w.gl.dim R_124 = 2`** (`DIM_000005`). -/
@[dart_ring_fact]
theorem R_124_weakGlobalDim_eq : weakGlobalDim R_124 = 2 :=
  R124GlDim.eq_two_of_le_of_not_le R124GlDim.weakGlobalDim_le_two
    R124GlDim.not_weakGlobalDim_le_one
end

end DartLean
