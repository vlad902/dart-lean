module

public import DartLean.Slop.RingProperties.P_133.Def
public import TauCeti.RingTheory.AdicCompletion.LocalRing

@[expose] public section

namespace DartLean

universe u

open IsLocalRing

/-! # Permanence of regularity under completion

Stacks [07NY](https://stacks.math.columbia.edu/tag/07NY) (Lemma 15.44.4): *a Noetherian local
ring `A` is regular if and only if its completion `Â` is regular*, and Stacks
[07NV](https://stacks.math.columbia.edu/tag/07NV): `dim Â = dim A`.  Both are TauCeti's
(`TauCeti.AdicCompletion.isRegularLocalRing_iff`, `TauCeti.AdicCompletion.ringKrullDim_eq`); the
direction "regular ⟹ completion regular" is a TauCeti instance; this file states the forms used
here.
-/

/-- **The completion of a Noetherian local ring has dimension at least that of the ring.** -/
theorem ringKrullDim_le_adicCompletion (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] :
    ringKrullDim A ≤ ringKrullDim (AdicCompletion (maximalIdeal A) A) :=
  (TauCeti.AdicCompletion.ringKrullDim_eq (I := maximalIdeal A) le_rfl).ge

/-- The `𝔪`-adic completion of a regular local ring, packaged for `localCompletion`. -/
theorem isRegularLocalRing_localCompletion (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    IsRegularLocalRing (localCompletion A) :=
  inferInstance

end DartLean
