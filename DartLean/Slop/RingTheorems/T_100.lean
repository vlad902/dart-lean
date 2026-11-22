module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_31.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000100`: semilocal ⟹ top regular.

`P_24 R` ("semilocal") is `IsArtinianRing (R ⧸ J(R))`; `P_31 R` ("top regular") is von Neumann
regularity of `R ⧸ J(R)`, i.e. `∀ x : R ⧸ J(R), ∃ y, x = x * y * x`.

The proof is the standard chain: `R ⧸ J(R)` is semiprimitive
(`Ring.jacobson_quotient_jacobson`), so if it is Artinian it is *semisimple*
(`IsArtinianRing.isSemisimpleRing_iff_jacobson`), and a semisimple ring is von Neumann regular
(`isVonNeumannRegular_of_isSemisimpleRing`, in `DartLean/Slop/Regular/VonNeumannRegular.lean`). Note that only the quotient is assumed Artinian, so nothing
stronger than DART's "semilocal" is used.

"Top regular" is this repo's `P_31`, and the connecting `IsSemisimpleRing → vNr` step lives in
`DartLean/Slop/Regular/VonNeumannRegular.lean`.

Both `P_24` and `P_31` are `SymmetricRingProperty`, matching `side = 0` on both `ring_deduced`
calls in DART's rule. -/
@[dart_ring_theorem]
theorem T_100 : P_24 R → P_31 R := by
  dsimp [P_24, P_31]
  intro h
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  exact isVonNeumannRegular_of_isSemisimpleRing _

end DartLean
