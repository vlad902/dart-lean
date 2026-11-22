module

public import DartLean.Slop.RingProperties.P_56.Def
public import DartLean.Slop.RingProperties.P_58.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000302`: "ring is Euclidean field ===> ring is ordered field".

**This rule is definitional under our encoding.** `P_56` (Euclidean field) is built by
`SymmetricRingProperty.ofFieldProperty` as `IsField R` together with a `LinearOrder R`, an
`IsStrictOrderedRing R`, *and* the extra condition "every nonnegative element is a square";
`P_58` (ordered field) is the very same wrapper with the first three components and no square
condition. So the proof is a projection: drop the last component.

Both properties are `SymmetricRingProperty` (fields are commutative, so `.ofFieldProperty`
supplies the symmetry), so there is no handedness choice to make. DART's rule is accurate as
stated and needs no extra hypothesis — `IsField` already rules out the zero ring. -/
@[dart_ring_theorem]
theorem T_302 : P_56 R → P_58 R := by
  dsimp [P_56, P_58]
  rintro ⟨hfield, linOrd, hstrict, -⟩
  exact ⟨hfield, linOrd, hstrict⟩

end DartLean
