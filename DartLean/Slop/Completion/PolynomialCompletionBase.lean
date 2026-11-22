module

public import DartLean.Slop.Completion.CompletionBaseChange
public import DartLean.Slop.RingProperties.P_133.Def

@[expose] public section

universe u

namespace DartLean

open Polynomial IsLocalRing

/-!
# `A[x]_Q` and `A^∧[x]_{Q'}` have the same completion

This is item (α) of Stacks' step 2 in the proof of
[07PV](https://stacks.math.columbia.edu/tag/07PV).  Let `A` be a Noetherian local ring, `A^∧` its
completion, and `Q ⊆ A[x]` a prime containing `𝔪 A[x]`.  Put `Q' = Q · A^∧[x]`.  Then `Q'` is
prime and

  `(A[x]_Q)^∧ ≃+* (A^∧[x]_{Q'})^∧`,

compatibly with `A[x]_Q → A^∧[x]_{Q'}`.

The mechanism is `DartLean.IsQuotientIso`: `A → A^∧` is an isomorphism modulo every power of `𝔪`
(`isQuotientIso_adicCompletion`), hence so is `A[x] → A^∧[x]` modulo every power of `𝔪 A[x]`
(`IsQuotientIso.polynomial`), hence — and this is the only real step —
modulo every power of *any* ideal containing `𝔪 A[x]` (`IsQuotientIso.mono`), in particular of
`Q`.  Localizing (`locCompletionEquiv`) finishes.
-/

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- The map `A[x] → A^∧[x]`. -/
noncomputable abbrev polyCompletionMap : A[X] →+* (localCompletion A)[X] :=
  Polynomial.mapRingHom (algebraMap A (localCompletion A))

/-- `A[x] → A^∧[x]` is an isomorphism modulo every power of `𝔪 A[x]`. -/
theorem isQuotientIso_polyCompletionMap_pow (n : ℕ) :
    IsQuotientIso (polyCompletionMap (A := A))
      (((maximalIdeal A).map (C : A →+* A[X])) ^ n) := by
  have h := (isQuotientIso_adicCompletion (maximalIdeal A) n).polynomial
  rwa [Ideal.map_pow] at h

/-- `A[x] → A^∧[x]` is an isomorphism modulo every power of a prime `Q ⊇ 𝔪 A[x]`. -/
theorem isQuotientIso_polyCompletionMap (Q : Ideal A[X])
    (hQ : ((maximalIdeal A).map (C : A →+* A[X])) ≤ Q) (n : ℕ) :
    IsQuotientIso (polyCompletionMap (A := A)) (Q ^ n) :=
  (isQuotientIso_polyCompletionMap_pow n).mono (Ideal.pow_right_mono hQ n)

/-- The `n = 1` case, with `Q ^ 1` unfolded. -/
theorem isQuotientIso_polyCompletionMap_one (Q : Ideal A[X])
    (hQ : ((maximalIdeal A).map (C : A →+* A[X])) ≤ Q) :
    IsQuotientIso (polyCompletionMap (A := A)) Q := by
  have h := isQuotientIso_polyCompletionMap Q hQ 1
  rwa [pow_one] at h

/-- `Q · A^∧[x]` is prime. -/
theorem isPrime_map_polyCompletionMap (Q : Ideal A[X]) [hQp : Q.IsPrime]
    (hQ : ((maximalIdeal A).map (C : A →+* A[X])) ≤ Q) :
    (Q.map (polyCompletionMap (A := A))).IsPrime :=
  (isQuotientIso_polyCompletionMap_one Q hQ).isPrime_map hQp

end DartLean
