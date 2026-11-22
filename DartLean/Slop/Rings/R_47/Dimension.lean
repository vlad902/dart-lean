module

public import DartLean.Slop.Rings.R_47.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD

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

end DartLean
