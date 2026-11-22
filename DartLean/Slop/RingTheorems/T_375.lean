module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_119.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000375`: "ring is analytically normal ===> ring is local".

`P_119` ("analytically normal") is defined — following DART's own wording, see
`DartLean/Slop/RingProperties/P_119/Def.lean` — as *a local ring whose `m`-adic completion is a
normal ring*, so localness is literally the first component of the predicate and the implication
is a projection (exactly as for `T_466`, analytically unramified ⟹ local).

Both properties are `SymmetricRingProperty`s, so no sidedness is involved, and no hypothesis
beyond DART's is needed. -/
@[dart_ring_theorem]
theorem T_375 : P_119 R → P_23 R := by
  dsimp [P_119, P_23]
  rintro ⟨hcomm, hloc, -⟩
  exact hloc

end DartLean
