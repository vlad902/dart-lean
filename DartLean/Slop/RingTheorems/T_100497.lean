module

public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100497` — a countable ring is not a complete DVR

**Citation:** see `T_100497/CITE.yaml`.

Proof (`continuum_le_mk_of_isAdicComplete_of_isDiscreteValuationRing`): for a uniformizer `t`,
the digit expansions `∑ εₙ tⁿ`, `ε ∈ {0,1}^ℕ`, converge and are pairwise distinct, so
`2^ℵ₀ ≤ |R|`. -/

variable {R : Type u} [Ring R]

/-- **T_100497** (DaRT side codes `0 ⟹ ¬0`): a countable ring is not a complete DVR. -/
@[dart_ring_theorem]
theorem T_100497 : P_149 R → ¬ P_161 R := by
  intro h149 h161
  have hc : IsMulCommutative R := h161.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Countable R := h149
  exact not_P_161_of_countable' R h161

end DartLean
