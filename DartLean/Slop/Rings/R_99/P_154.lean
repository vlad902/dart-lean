module

public import DartLean.Slop.Rings.R_99.Def
public import DartLean.Slop.Distributive.PreValuationDistributive
public import DartLean.Slop.RingProperties.P_154.Def

@[expose] public section

namespace DartLean

/-! ## `R_99` is a uniserial domain

`R_99 prm = addValuationRing prm.v` is the valuation ring of an additive valuation, hence a
chain ring (`preValuationRing_addValuationRing`, `DartLean/Slop/Valuation/AddValuationRing.lean`) — this
needs no hypothesis on the value group beyond being a `LinearOrderedAddCommGroupWithTop`, so in
particular it holds regardless of `prm.n`.  Chained with `P_76_left_of_preValuationRing`
(`DartLean/Slop/Distributive/PreValuationDistributive.lean`, built for exactly this cluster of cells) and the
`IsDomain` instance already on `R_99 prm`, this gives `PROP_000154` ("uniserial domain").

DaRT records `PROP_000154` `has_on_left = has_on_right = True` for `RING_000099`.  `P_154` is a
plain (non-symmetric) `RingProperty` (DaRT: `symmetric = false`), so both sides are separate
theorems; since `R_99 prm` is commutative, `.right` follows from `.left` via
`RingProperty.right_of_isMulCommutative`. -/

noncomputable instance (prm : R_99.Param.{u}) : PreValuationRing (R_99 prm) :=
  preValuationRing_addValuationRing prm.v

/-- **`PROP_000154` ("uniserial domain") holds for `RING_000099` on the left.** -/
@[dart_ring_property]
theorem P_154_left_R_99 (prm : R_99.Param.{u}) : P_154.left (R_99 prm) :=
  ⟨inferInstance, P_76_left_of_preValuationRing (R_99 prm)⟩

/-- **`PROP_000154` ("uniserial domain") holds for `RING_000099` on the right.** -/
@[dart_ring_property]
theorem P_154_right_R_99 (prm : R_99.Param.{u}) : P_154.right (R_99 prm) :=
  RingProperty.right_of_isMulCommutative inferInstance (P_154_left_R_99 prm)

end DartLean
