module

public import DartLean.RingProperty
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_29.Def

@[expose] public section

namespace DartLean

/-- DART's "top simple Artinian" (`PROP_000030`): the quotient `R ⧸ J(R)` by the Jacobson radical
is a simple Artinian ring.

Stated for general (not necessarily commutative) rings, using the two-sided-ideal quotient
`R ⧸ Ring.jacobson R`. This is exactly the conjunction of `P_29` ("top simple") and `P_24`
("semilocal", i.e. `R ⧸ J(R)` Artinian), so both `well_defined` and `symmetric` are obtained by
invoking those two properties' proofs componentwise.

DART marks `PROP_000030` `symmetric: true`, and this is a `SymmetricRingProperty` with a real
proof — inherited from `P_29.symmetric` and `P_24.symmetric`, both of which rest on the left-right
symmetry of the Jacobson radical proved as `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff` and in
`DartLean/Slop/Radicals/JacobsonIdempotent.lean` (`ker_op_quotient_mk`). -/
@[dart_property]
def P_30 : SymmetricRingProperty where
  toPred R := IsSimpleRing (R ⧸ Ring.jacobson R) ∧ IsArtinianRing (R ⧸ Ring.jacobson R)
  well_defined φ h := ⟨P_29.well_defined φ h.1, P_24.well_defined φ h.2⟩
  symmetric h := ⟨P_29.symmetric h.1, P_24.symmetric h.2⟩

section

universe v w

/-- `P_30` is invariant under `ULift`. -/
theorem P_30.ulift_iff : RingPropertyULifts.{v, w} P_30 P_30 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P_29.ulift_iff.mp h1, P_24.ulift_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P_29.ulift_iff.mpr h1, P_24.ulift_iff.mpr h2⟩

end

end DartLean
