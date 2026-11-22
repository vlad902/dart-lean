module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_101.Def
public import Mathlib.Data.Finsupp.Encodable
public import DartLean.Slop.Polynomial.RatFuncOrder

@[expose] public section

/-! # `R_101`: ring-property facts

Proofs of `P_m` facts about `R_101` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℚ(x)` is an ordered field (e.g. with `x` infinitely large; here we reuse the order induced by
an embedding into `ℝ` from `ratFunc_exists_archimedean_order`). -/
@[dart_ring_property]
theorem P_58_R_101 : P_58 R_101 := by
  obtain ⟨ord, hstrict, -⟩ := ratFunc_exists_archimedean_order
  let := ord
  let := hstrict
  exact P_58_of_isStrictOrderedRing (RatFunc ℚ)

end

section

@[dart_ring_property]
theorem P_149_R_101 : P_149 R_101 := by
  dsimp [P_149, R_101]
  have h1 : Countable (Polynomial ℚ) := by
    have h0 : Countable (AddMonoidAlgebra ℚ ℕ) := by
      have : Countable (ℕ →₀ ℚ) := by infer_instance
      exact Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
    exact h0
  have h2 : Countable (FractionRing (Polynomial ℚ)) := by
    unfold FractionRing Localization OreLocalization; infer_instance
  exact Function.Injective.countable RatFunc.toFractionRing_injective

end

end DartLean
