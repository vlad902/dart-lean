module

public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_91.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000323`: *"ring is dual on the left and right `===>` ring is semiperfect."*

**Handedness.** `PROP_000091` (dual ring) carries side code `1` ("on the left and right"), spelled
`P_91.left R ∧ P_91.right R`; `P_91.left R` is `l.ann (r.ann B) = B` for every left ideal `B` and
`P_91.right R` is the mirror statement for right ideals. `PROP_000025` (semiperfect) has side `0`
and `P_25` is a `SymmetricRingProperty`, so the conclusion is `P_25 R`, which unfolds to
`P_24 R ∧ P25.LiftRad R`, i.e. *(a)* `R ⧸ J(R)` is Artinian (semilocal) and *(b)* idempotents lift
modulo `J(R)`.

Both halves come from `DartLean/Slop/QuasiFrobenius/DualRing.lean`, which formalizes Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP 2003, Proposition 6.17(2), p. 142 ("every dual ring is
semiperfect") by the supplement route, but without Nicholson–Yousif's Theorem B.28: instead of
characterizing semiperfectness by supplements, `exists_isIdempotentElem_of_dual` shows directly
that `_R R` is a lifting module, from which `isArtinianRing_quotient_jacobson` (the submodule
lattice of `R ⧸ J(R)` is complemented, hence `R ⧸ J(R)` is a cyclic semisimple module, hence
Artinian) and `exists_isIdempotentElem_sub_mem_jacobson` (idempotents lift) both follow. -/
@[dart_ring_theorem]
theorem T_323 : P_91.left R ∧ P_91.right R → P_25 R := by
  rintro ⟨hl, hr⟩
  have hL : IsLeftDualRing R := isLeftDualRing_iff.mp hl
  have hR : IsRightDualRing R := isRightDualRing_of_P91 hr
  refine ⟨isArtinianRing_quotient_jacobson hL hR, P25.liftRad_iff.mpr fun x hx => ?_⟩
  obtain ⟨e, he, hex⟩ := exists_isIdempotentElem_sub_mem_jacobson hL hR x hx
  exact ⟨e, he, hex⟩

end DartLean
