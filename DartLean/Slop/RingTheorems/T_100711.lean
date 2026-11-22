module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100711` — complete local ∧ reduced ⟹ analytically unramified

**Proof.**  Elementary; no literature source is known.  For
a complete local ring `R` the canonical map `R → R̂` is bijective (`AdicCompletion.of_injective`,
`AdicCompletion.of_surjective`), hence a ring isomorphism, and reducedness transports along it.
Together with `T_100710`: for complete local rings, analytically unramified ⟺ reduced.

**Statement vs. entry.**  Same as the entry. -/

/-- For a complete local ring the canonical map to the `𝔪`-adic completion is a ring
isomorphism. -/
noncomputable def adicCompletionEquivOfIsAdicComplete (A : Type u) [CommRing A] (I : Ideal A)
    [IsAdicComplete I A] : A ≃+* AdicCompletion I A :=
  RingEquiv.ofBijective (algebraMap A (AdicCompletion I A))
    ⟨AdicCompletion.of_injective I A, AdicCompletion.of_surjective I A⟩

variable {R : Type u} [Ring R]

/-- **T_100711** (matching `T_100711/LOG.yaml`, side codes `0:143 ∧ 0:10 ⟹ 0:120`):
*complete local ∧ reduced ⟹ analytically unramified.* -/
@[dart_ring_theorem]
theorem T_100711 : P_143 R ∧ P_10 R → P_120 R := by
  rintro ⟨⟨hc, hloc, hcomp⟩, hred⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc, hloc, ?_⟩
  have e := adicCompletionEquivOfIsAdicComplete R (maximalIdeal R)
  have : IsReduced R := hred
  exact isReduced_of_injective e.symm.toRingHom e.symm.injective

end DartLean
