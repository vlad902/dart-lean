module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_120.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000466`: "ring is analytically unramified ===> ring is local".

`P_120` ("analytically unramified") is defined (following DART's own wording) as *a local ring
whose `m`-adic completion is reduced*, so localness is literally part of the predicate and the
implication is a projection.  Both properties are `SymmetricRingProperty`s, so no sidedness is
involved.
-/
@[dart_ring_theorem]
theorem T_466 : P_120 R → P_23 R := by
  dsimp [P_120, P_23]
  rintro ⟨hcomm, hloc, -⟩
  exact hloc

end DartLean
