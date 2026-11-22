module

public import DartLean.Slop.RingProperties.P_120.Def

@[expose] public section

universe u

namespace DartLean

/-! # A local ring with nilpotent maximal ideal is its own completion

If some power of `I` is `⊥` then `R` is `I`-adically separated, so `R` embeds in its
`I`-adic completion; in particular the completion inherits every nonzero nilpotent of `R`.
For a *local* ring whose maximal ideal is nilpotent — i.e. an Artinian local ring — this says
that `R` is analytically unramified (`PROP_000120`) only if `R` is already reduced, which for
such a ring means `R` is a field.

DART uses exactly this for `RING_000023 = 𝔽₂[x, y]/(x, y)²`: *"it is complete local, but not
reduced"*. -/

/-- **A ring in which some power of `I` vanishes is `I`-adically separated.** -/
theorem isHausdorff_of_pow_eq_bot {R : Type u} [CommRing R] {I : Ideal R} {n : ℕ}
    (h : I ^ n = ⊥) : IsHausdorff I R := by
  refine ⟨fun x hx ↦ ?_⟩
  have h2 := hx n
  rw [SModEq.zero] at h2
  rw [show (I ^ n • ⊤ : Ideal R) = ⊥ by rw [h]; simp] at h2
  simpa using h2

/-- **A separated local ring that is not reduced lacks `PROP_000120`** (analytically
unramified): `R` embeds into its `𝔪`-adic completion, so a nonzero nilpotent of `R` survives. -/
theorem not_P_120_of_not_isReduced (R : Type u) [CommRing R] [IsLocalRing R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R] (hred : ¬ IsReduced R) : ¬ P_120 R := by
  rintro ⟨hcomm, hloc, hcompl⟩
  refine hred ?_
  have hinj : Function.Injective
      (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) :=
    AdicCompletion.of_injective _ R
  exact isReduced_of_injective
    (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) hinj

end DartLean
