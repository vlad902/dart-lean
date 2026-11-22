module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Radicals.SimpleRing

@[expose] public section

universe u

namespace DartLean

/-! # `MP_4` for any `SymmetricRingProperty.ofFieldProperty`

Every DART property of the shape "a field satisfying `pred`" (`P_55`, `P_56`, ..., defined via
`SymmetricRingProperty.ofFieldProperty`) shares the same `MP_4` (quotients) proof: a field's only
two-sided ideals are `⊥`/`⊤` (it's a division ring, hence simple —
`DivisionRing.isSimpleRing`/`SimpleRing.ringEquivQuotientOfNeTop`), so a proper ideal is forced to
`⊥` and the quotient is isomorphic to the field itself. Any isomorphism-invariant `pred` then
transfers for free. This generalizes the argument in `P_2/Meta.lean`'s `MP_4_P_2` (division
rings) from a bare `IsDivisionRing`-style predicate to the `∃ (h : IsField R), pred R` shape that
`ofFieldProperty` wraps every field-characterizing property in. -/

/-- Generic `MP_4` (quotients) argument for any `SymmetricRingProperty` `P` whose predicate
implies `IsField R` — in particular for any `SymmetricRingProperty.ofFieldProperty pred hwelldef`,
via `hfield := fun h ↦ h.1`. A field is a division ring, hence simple
(`DivisionRing.isSimpleRing`), so a proper ideal is forced to `⊥`
(`SimpleRing.ringEquivQuotientOfNeTop`) and the quotient is isomorphic to the field itself; `P`'s
own `well_defined` (isomorphism-invariance) then transports the property across that
isomorphism — no need to unpack `pred`/`hwelldef` by hand. -/
theorem MP_4_of_isField {P : SymmetricRingProperty}
    (hfield : ∀ {R : Type u} [Ring R], P.toPred R → IsField R) :
    MP_4 P.toRingProperty := by
  dsimp [MP_4]
  intro R _ I hI h
  have hf := hfield h
  let _ := hf.toField
  let _ := DivisionRing.isSimpleRing R
  exact P.well_defined (SimpleRing.ringEquivQuotientOfNeTop I hI) h

end DartLean
