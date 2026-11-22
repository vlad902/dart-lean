module

public import DartLean.Slop.Rings.R_47.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Rings.R_47.P_21
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable

@[expose] public section

open Cardinal

namespace DartLean

/-- Krull dimension `0`: the (nil) maximal ideal `ker ε_47` is contained in every prime. -/
@[dart_ring_fact]
theorem R_47_krullDim_eq : ringClassicalKrullDim R_47 = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have h0 : Ring.KrullDimLE 0 R_47 := by
    refine Ring.KrullDimLE.mk₀ fun P hP ↦ ?_
    have hle : RingHom.ker ε_47 ≤ P := by
      intro x hx
      obtain ⟨n, hn⟩ := R_47_isNilpotent_of_ε_eq_zero (RingHom.mem_ker.mp hx)
      exact hP.mem_of_pow_mem n (hn ▸ P.zero_mem)
    exact (R_47_ker_ε_isMaximal.eq_of_le hP.ne_top hle) ▸ R_47_ker_ε_isMaximal
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]; exact h0
  · exact Order.krullDim_nonneg

@[dart_ring_fact]
theorem R_47_card_eq : Cardinal.mk R_47 = ℵ₀ := by
  refine le_antisymm ?_ (Cardinal.infinite_iff.mp inferInstance)
  have hS : Cardinal.mk S_47 ≤ ℵ₀ := by
    have : Countable S_47 := by
      have : Countable (dyadicMonoid →₀ ℚ) := inferInstance
      exact Function.Injective.countable AddMonoidAlgebra.coeff_injective
    exact Cardinal.mk_le_aleph0
  exact le_trans (Cardinal.mk_le_of_surjective π_47_surjective) hS

/-- DART's `DIM_000002` (composition length) for `RING_000047`: `∞`.  The Jacobson radical of `R_47` is not nilpotent (`not_P_21_R_47`), while an Artinian ring is semiprimary (`T_8`) and so has nilpotent radical. -/
@[dart_ring_fact]
theorem R_47_length_eq : Module.length R_47 R_47 = ⊤ :=
  length_self_eq_top_of_not_P_21 not_P_21_R_47

/-- DART's `DIM_000002` (composition length) for `RING_000047`, **right** value: `∞`.
`R_47` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_47_length_op_eq : Module.length R_47ᵐᵒᵖ R_47ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_47]; exact R_47_length_eq

end DartLean
