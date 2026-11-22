module

public import DartLean.Slop.Rings.R_195.Socle

/-! # Basic structure of `R_195`

Namespace `R_195`: `e195_inj_iff` (eight-parameter injectivity of `e195`).
-/

@[expose] public section

namespace DartLean

namespace R_195

/-- Two elements of `R_195` given by parameters are equal iff all eight parameters are equal. -/
theorem e195_inj_iff_basics {a c w a' c' w' : ℤ} {b d u v z b' d' u' v' z' : ZMod 2} :
    e195 a b c d u v w z = e195 a' b' c' d' u' v' w' z' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ u = u' ∧ v = v' ∧ w = w' ∧ z = z' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg πa h
    · simpa using congrArg sb h
    · simpa using congrArg sc h
    · simpa using congrArg sd h
    · simpa using congrArg πu h
    · simpa using congrArg sv h
    · simpa using congrArg πw h
    · simpa using congrArg πz h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

end R_195

end DartLean
