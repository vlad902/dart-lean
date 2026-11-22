module

public import Mathlib.Data.ZMod.Basic

/-! # Small `ZMod` case lemmas

Decidable facts about `ZMod 2` and `ZMod 8` used by several ring witnesses:
`DartLean.SemiArtinianCompletion.zmod2_cases`, `DartLean.NielsenACCP.zmod2_eq_one`,
`DartLean.SemiArtinianCompletion.zmod2_cases`, `DartLean.ZMod8_isUnit_iff` and
`DartLean.ZMod8_sq_eq_one_or`.
-/

@[expose] public section

namespace DartLean.SemiArtinianCompletion

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

end DartLean.SemiArtinianCompletion

namespace DartLean.NielsenACCP

theorem zmod2_eq_one {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  revert c; decide

end DartLean.NielsenACCP

namespace DartLean.PathAlgebraA3Witness

end DartLean.PathAlgebraA3Witness

namespace DartLean

theorem ZMod8_isUnit_iff (a : ZMod 8) : IsUnit a ↔ a.val % 2 = 1 := by
  revert a; decide

end DartLean

namespace DartLean

theorem ZMod8_sq_eq_one_or (a : ZMod 8) : a * a = 1 ∨ (1 - a) * (1 - a) = 1 := by
  revert a; decide

end DartLean
