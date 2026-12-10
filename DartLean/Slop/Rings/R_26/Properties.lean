module

public import DartLean.Slop.Rings.R_26.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

namespace DartLean

universe u

/-- `PROP_000149` (countable) for `RING_000026`: `R_110` is countable, hence so is `M₂(R_110)`. -/
@[dart_ring_property]
theorem P_149_R_26 (prm : R_26.Param.{u}) : P_149 (R_26 prm) := by
  dsimp [P_149]
  infer_instance

/-- `PROP_000035` (reversible) fails for `RING_000026`: `e₀₁ e₁₁ = e₀₁ ≠ 0` but `e₁₁ e₀₁ = 0`. -/
@[dart_ring_property]
theorem not_P_35_R_26 (prm : R_26.Param.{u}) : ¬ P_35 (R_26 prm) := by
  intro h
  have h' : ∀ a b : Matrix (Fin 2) (Fin 2) (R_110 prm), a * b = 0 → b * a = 0 := h
  have key := h' (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R_110 prm))
    (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : R_110 prm))
    (Matrix.single_mul_single_of_ne _ _ _ 0 (by decide) _)
  rw [Matrix.single_mul_single_same] at key
  have := congrFun (congrFun key 0) 1
  simp at this

end DartLean
