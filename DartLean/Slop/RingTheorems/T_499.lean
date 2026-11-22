module

public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_160.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000499`: "ring is discrete valuation ring ===> ring is not field".

Note the unusual shape: DART's conclusion is `ring_deduced("lacks", 0, 54)`, i.e. a *negated*
conclusion, so the Lean statement is `P_160 R → ¬ P_54 R` rather than the usual
`P_160 R → P_54 R`.

`P_160` bundles `IsMulCommutative R`, `IsDomain R` and `IsDiscreteValuationRing R`; `P_54` is
`IsField R`. Mathlib's `IsDiscreteValuationRing.not_isField` is an exact match once the
`CommRing R` instance is extracted from the `IsMulCommutative` witness that
`SymmetricRingProperty.ofCommRingProperty` carries.

This holds in our encoding because Mathlib's `IsDiscreteValuationRing` requires the maximal ideal to be
nonzero (a field is excluded by fiat, not by accident), which is the standard convention and
matches DART's. -/
@[dart_ring_theorem]
theorem T_499 : P_160 R → ¬ P_54 R := by
  dsimp [P_160, P_54]
  rintro ⟨hcomm, hdom, hdvr⟩ hfield
  let : CommRing R := IsMulCommutative.instCommRing
  exact IsDiscreteValuationRing.not_isField R hfield

end DartLean
