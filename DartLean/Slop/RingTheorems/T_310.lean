module

public import DartLean.Slop.RingProperties.P_58.Def
public import DartLean.RingProperties.P_60.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000310`: "ring is ordered field ===> ring is characteristic 0 field".

Both properties are built with `.ofFieldProperty`, so both sides carry the same `IsField R`
witness and it is simply passed through; the mathematical content is entirely in the second
component. `P_58` supplies a `LinearOrder R` together with `IsStrictOrderedRing R`, and Mathlib's
`IsStrictOrderedRing.toCharZero` (the usual `0 < 1 < 1 + 1 < ⋯` argument, so no `n • 1` can
vanish) turns exactly that into `CharZero R`.

Note the field structure is *not* needed for the characteristic-zero conclusion — any strictly
ordered ring is already of characteristic zero — so under our encoding the "field" half of the
hypothesis only serves to match `P_60`'s own field wrapper. -/
@[dart_ring_theorem]
theorem T_310 : P_58 R → P_60 R := by
  dsimp [P_58, P_60]
  rintro ⟨hfield, linOrd, hstrict⟩
  let := linOrd
  have := hstrict
  exact ⟨hfield, IsStrictOrderedRing.toCharZero⟩

end DartLean
