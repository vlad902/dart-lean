module

public import DartLean.Slop.MonoidAlgebra.GroupAlgebraStar

@[expose] public section

namespace DartLean

/-! # A group algebra over a commutative ring is isomorphic to its opposite

The antipode `g ↦ g⁻¹` is an anti-automorphism of `k[G]` for any group `G`, so
`k[G] ≃+* k[G]ᵐᵒᵖ` whenever `k` is commutative.  Consequently, for every `RingProperty` `P`,
`P.left k[G] ↔ P.right k[G]` — no chiral DART cell for a group ring needs its two sides proved
separately.  (This is Marks's remark in *Reversible and symmetric rings*, p. 316: *"for `kG`,
left duo is equivalent to right duo because of the existence of the involution on `kG` defined
by `g ↦ g⁻¹`"*.)

`DartLean/Slop/MonoidAlgebra/GroupAlgebraStar.lean` already builds the `StarRing` (its `PROP_000163` content);
this is just that star, packaged as the `RingEquiv` that `RingProperty.well_defined` consumes. -/
noncomputable def groupAlgebraOpRingEquiv (k G : Type*) [CommRing k] [Group G] :
    MonoidAlgebra k G ≃+* (MonoidAlgebra k G)ᵐᵒᵖ :=
  letI := GroupAlgebraStar.starRing k G
  starRingEquiv

end DartLean
