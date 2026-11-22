module

public import DartLean.Slop.Framework.CountabilityTools
public import Mathlib.FieldTheory.RatFunc.Defs

/-! # Countability of rational function fields

`countable_ratFunc` (any countable field), `countable_ratFunc_rat`.
-/

@[expose] public section

namespace DartLean

/-- `K(X)` is countable when `K` is. -/
theorem countable_ratFunc {K : Type*} [Field K] [Countable K] : Countable (RatFunc K) := by
  have : Countable (FractionRing (Polynomial K)) := by
    unfold FractionRing Localization OreLocalization; infer_instance
  exact Function.Injective.countable RatFunc.toFractionRing_injective

/-- `ℚ(X)` is countable. -/
theorem countable_ratFunc_rat : Countable (RatFunc ℚ) := countable_ratFunc

end DartLean
