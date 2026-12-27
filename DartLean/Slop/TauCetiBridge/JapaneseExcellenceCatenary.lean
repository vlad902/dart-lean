module

public import DartLean.Slop.Valuation.AddValuationRing
public import TauCeti.RingTheory.Valuation.AddValuation

@[expose] public section

/-! # Bridges between TauCeti and DART notions (Japanese, excellence, catenary)

* `addValuationRing_eq_integer`: the valuation subring of an additive valuation is
  `(AddValuation.toValuation v).integer`.
-/

namespace DartLean

/-- The valuation subring `{a | 0 ≤ v a}` of an additive valuation `v` agrees with
`(AddValuation.toValuation v).integer`. -/
theorem addValuationRing_eq_integer {K Γ : Type*} [Field K]
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ) :
    addValuationRing v = (AddValuation.toValuation v).integer := by
  ext x
  rw [mem_addValuationRing_iff, AddValuation.mem_integer_toValuation_iff]

end DartLean
