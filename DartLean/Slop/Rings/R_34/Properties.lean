module

public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.Rings.R_34.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.CountabilityTools

@[expose] public section

/-! # `R_34`: ring-property facts

Proofs of `P_m` facts about `R_34` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℤ[(1 + √−19)/2]` is excellent: DART's reason is "finite extension of an excellent ring
(the integers)".  It is module-finite, hence of finite type, over `ℤ`. -/
@[dart_ring_property]
theorem P_136_R_34 : P_136 R_34 :=
  P_136_of_finiteType_int R_34 inferInstance

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000034`
(`ℤ[(1+√-19)/2]`), with reason "equipotent to `ℤ × ℤ`": it is `ℤ[X]/(X² - X + 5)`, a quotient of
the countable ring `ℤ[X]`. -/
@[dart_ring_property]
theorem P_149_R_34 : P_149 R_34 := by
  dsimp [P_149, R_34]
  exact Ideal.Quotient.mk_surjective.countable

end

end DartLean
