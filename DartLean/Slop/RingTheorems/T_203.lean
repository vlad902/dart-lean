module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_83.Def


@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000203`: *"ring is Dedekind finite AND ring is principally injective on the right
`===>` ring is co-Hopfian on the right."*

Side codes: `PROP_000041` (Dedekind finite) has side code `0` and is a `SymmetricRingProperty`,
so it appears bare as `P_41 R`.  `PROP_000095` (principally injective) and `PROP_000083`
(co-Hopfian) both have side code `3` ("on the right") and are plain `RingProperty`s.

`.right := toPred Rᵐᵒᵖ` mechanically, so side `3` is `.right` directly on both (see the corrected
note in `T_417`'s docstring) — that's exactly `T_203_right` below, obtained by running `DartLean.isUnit_of_leftAnn_eq_bot` at
`Rᵐᵒᵖ`. The mirror image, `.left` on both, is kept as `T_203_mirror`; it is what `DartLean.isUnit_of_leftAnn_eq_bot` proves
outright, since the extension argument produces the one-sided inverse on the same side as the
injectivity hypothesis. -/
theorem T_203_mirror : P_41 R ∧ P_95.left R → P_83.left R := fun ⟨hdf, hpi⟩ _ hx =>
  DartLean.isUnit_of_leftAnn_eq_bot hdf hpi hx

/-- DART `LOG_000203` read literally: Dedekind finite plus **right** principal injectivity gives
right co-Hopfian-ness. -/
@[dart_ring_theorem]
theorem T_203 : P_41 R ∧ P_95.right R → P_83.right R := fun ⟨hdf, hpi⟩ _ hx =>
  DartLean.isUnit_of_leftAnn_eq_bot (R := Rᵐᵒᵖ) (P_41.symmetric hdf) hpi hx

end DartLean
