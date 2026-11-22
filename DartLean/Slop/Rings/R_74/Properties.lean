module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_74.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.Rings.R_74.Euclidean
public import DartLean.Slop.Rings.R_74.P_163
public import DartLean.Slop.Framework.StarChirality

@[expose] public section

/-! # `R_74`: ring-property facts

Proofs of `P_m` facts about `R_74` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000065` ("principal ideal domain") for `RING_000074`**, the Hurwitz quaternions.
DART records `has_on_left = has_on_right = true`, reason *"because of division algorithm"*.

`R_74` is a domain (a subring of `ℍ[ℚ]`) and every left ideal is principal
(`R_74_isPrincipalIdealRing`), by the norm-Euclidean division of `Euclidean.lean`. -/
@[dart_ring_property]
theorem P_65_left_R_74 : P_65.left R_74 := ⟨inferInstance, R_74_isPrincipalIdealRing⟩

/-- The right-hand cell: quaternion conjugation is an involution of the Hurwitz order, so
`R_74 ≃+* R_74ᵐᵒᵖ` and every right ideal is principal too. -/
@[dart_ring_property]
theorem P_65_right_R_74 : P_65.right R_74 :=
  RingProperty.right_of_starRing R_74.starRing P_65_left_R_74

end

section

/-- `ℍ[ℚ]` is countable: it is `ℚ⁴` as a set. -/
theorem countable_quaternion_rat : Countable (Quaternion ℚ) :=
  Countable.of_equiv _ (QuaternionAlgebra.equivProd (R := ℚ) (-1) 0 (-1)).symm

/-- DART records `PROP_000149` (countable) as **true** for `RING_000074` (Hurwitz quaternions),
with reason "equipotent to `ℤ⁴`": it is a subring of the countable ring `ℍ[ℚ]`. -/
@[dart_ring_property]
theorem P_149_R_74 : P_149 R_74 := by
  dsimp [P_149, R_74]
  have := countable_quaternion_rat
  infer_instance

end

end DartLean
