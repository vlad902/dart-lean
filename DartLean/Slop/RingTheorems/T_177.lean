module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingTheorems.T_195

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- A reversible ring is *semicommutative* (`SI`): `a * b = 0` forces `a * r * b = 0` for every
`r`. Indeed `a * b = 0` gives `b * a = 0`, hence `b * (a * r) = 0`, hence — reversing once more
— `(a * r) * b = 0`.

This is the first step of the classical proof that a reversible ring is 2-primal; the second
step (semicommutative ⟹ 2-primal) is `T_195`. -/
theorem semicommutative_of_reversible (hrev : ∀ a b : R, a * b = 0 → b * a = 0)
    (a b r : R) (hab : a * b = 0) : a * r * b = 0 := by
  have h1 : b * a = 0 := hrev a b hab
  have h2 : b * (a * r) = 0 := by rw [← mul_assoc, h1, zero_mul]
  exact hrev b (a * r) h2

/-- DART `LOG_000177`: *reversible ⟹ 2-primal*.

Both `P_35` (reversible: `a * b = 0 → b * a = 0`) and `P_34` (2-primal, formalized in this repo
as "every minimal prime two-sided ideal is completely prime") are `SymmetricRingProperty`s, so
neither takes a `.left`/`.right` suffix.

The implication is the classical chain reversible ⟹ semicommutative ⟹ 2-primal: the first
step is `semicommutative_of_reversible` above, the second is `T_195` (whose proof carries the
m-system / minimal-prime machinery for two-sided ideals, built in `T_147`). -/
@[dart_ring_theorem]
theorem T_177 : P_35 R → P_34 R := by
  intro hrev
  refine T_195 ?_
  dsimp [P_35] at hrev
  dsimp [P_32]
  exact fun a b hab r ↦ semicommutative_of_reversible hrev a b r hab

end DartLean
