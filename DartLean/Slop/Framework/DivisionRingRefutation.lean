module

public import DartLean.RingProperties.P_2.Def

@[expose] public section

namespace DartLean

/-! # A nonzero non-unit refutes `PROP_000002` (division ring)

The single one-line fact behind every `not_P_2_R_<n>` in this repo built from an explicit
witness: if some `x ≠ 0` fails to be a unit, `R` cannot satisfy `IsDivisionRing`'s
"every nonzero element is a unit" clause. No domain hypothesis is needed (contrast
`SocleNotDivisionRing.lean`'s `P_107_of_not_isUnit`, which does need one). -/
theorem not_P_2_of_not_isUnit {R : Type*} [Ring R] {x : R} (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    ¬ P_2 R := by
  dsimp [P_2, IsDivisionRing]
  rintro ⟨-, h⟩
  exact hx (h x hx0)

end DartLean
