module

public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Rings.R_30.Def

@[expose] public section

namespace DartLean

/-- `RING_000030` (`[[ℤ, ℤ/(2)], [0, ℤ/(2)]]`) is **directly irreducible** (`PROP_000038`): its only central idempotents are `0`
and `1`.  For a triangular ring `[[A, N], [0, B]]` with `N ≠ 0` this only needs the corner rings
`A`, `B` to have trivial idempotents — see `Triangular.central_isIdempotentElem_eq`. -/
@[dart_ring_property]
theorem P_38_R_30 : P_38 R_30 := by
  dsimp [P_38]
  exact fun p hp hc =>
    Triangular.central_isIdempotentElem_eq (A := ℤ) (B := ZMod 2) (N := R_30N)
      (fun _ ha => IsIdempotentElem.iff_eq_zero_or_one.mp ha) (fun _ hb => IsIdempotentElem.iff_eq_zero_or_one.mp hb) p hp hc


end DartLean
