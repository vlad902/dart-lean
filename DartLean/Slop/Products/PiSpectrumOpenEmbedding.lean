module

public import DartLean.Slop.Products.PiSpectrum
public import DartLean.Slop.CommutativeAlgebra.PrimeLocusIdempotentSplit

@[expose] public section

universe u

namespace DartLean

/-!
# Idempotent quotients cut out **clopen** pieces of `Spec`

Shared infrastructure for the `MP_5`/`MP_6` column (`P_141`/`P_142`, J-1/J-0).
This is the missing half of `DartLean/Slop/CommutativeAlgebra/PrimeLocusIdempotentSplit.lean`.

That file records that a surjection `φ : B ↠ C` with `ker φ = (1 - e)` for an idempotent `e`
induces a **closed** embedding `Spec C ↪ Spec B` with range `V(1 - e)`.  The point of this file is
that the very same range is *also* the basic open `D(e)`:

> for a prime `p`, `e · (1 - e) = 0 ∈ p`, so at least one of `e`, `1 - e` lies in `p`; and not
> both, since their sum is `1`.  Hence `V(1 - e) = D(e)`.

So `PrimeSpectrum.comap φ` is an **open** embedding as well, and in particular an *open map*:
images of opens are open.  Unlike the covering statements of `PrimeLocusIdempotentSplit.lean`,
**nothing here needs the idempotent family to be finite or complete** — one idempotent is enough.
That is exactly the `MP_6`-vs-`MP_5` distinction for the J-conditions: `P_142` (J-0) only ever
needs a nonempty open subset of *one* coordinate piece and so survives arbitrary products
(`MP_6_P_142`), whereas `P_141` (J-1) has to account for *all* of `Spec (∏ᵢRᵢ)`, including the
primes containing every coordinate idempotent, and only gets the finite statement (`MP_5_P_141`).
-/

namespace IdemSplit

variable {B C : Type u} [CommRing B] [CommRing C]

/-- **`V(1 - e) = D(e)` for an idempotent `e`.**  The closed set cut out by the complementary
idempotent is the basic open of `e`; this is why idempotent quotients cut out *clopen* pieces. -/
theorem zeroLocus_one_sub_eq_basicOpen {e : B} (he : IsIdempotentElem e) :
    PrimeSpectrum.zeroLocus ({1 - e} : Set B) =
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum B)) := by
  ext p
  have hp := p.isPrime
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen]
  constructor
  · intro h he'
    refine hp.ne_top (Ideal.eq_top_iff_one _ |>.2 ?_)
    simpa using p.asIdeal.add_mem h he'
  · intro h
    have h0 : e * (1 - e) ∈ p.asIdeal := by
      rw [mul_sub, mul_one, he.eq, sub_self]
      exact p.asIdeal.zero_mem
    exact (hp.mem_or_mem h0).resolve_left h

/-- The range of `Spec C → Spec B` induced by a surjection with idempotent-complementary kernel
is **open** — it is the basic open `D(e)`. -/
theorem isOpen_range_comap_of_idempotent_ker {φ : B →+* C} (hφ : Function.Surjective φ) {e : B}
    (he : IsIdempotentElem e) (hker : RingHom.ker φ = Ideal.span {1 - e}) :
    IsOpen (Set.range (PrimeSpectrum.comap φ)) := by
  rw [range_comap_of_surjective _ φ hφ, hker, PrimeSpectrum.zeroLocus_span,
    zeroLocus_one_sub_eq_basicOpen he]
  exact PrimeSpectrum.isOpen_basicOpen

/-- **An idempotent quotient is an open (and closed) embedding of spectra.**  Combines
`PrimeSpectrum.isClosedEmbedding_comap_of_surjective` with
`isOpen_range_comap_of_idempotent_ker`.  **No finiteness.** -/
theorem isOpenEmbedding_comap_of_idempotent_ker {φ : B →+* C} (hφ : Function.Surjective φ) {e : B}
    (he : IsIdempotentElem e) (hker : RingHom.ker φ = Ideal.span {1 - e}) :
    Topology.IsOpenEmbedding (PrimeSpectrum.comap φ) :=
  ⟨(PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ φ hφ).toIsEmbedding,
    isOpen_range_comap_of_idempotent_ker hφ he hker⟩

end IdemSplit

namespace PiSpec

variable {ι : Type u} {R : ι → Type u} [∀ i, CommRing (R i)]

/-- **Each coordinate of a product is a clopen piece of the spectrum.**  `Spec (R j) ↪ Spec (∏ᵢRᵢ)`
is an open embedding onto the basic open `D(idem R j)`.  **No finiteness** — this is the half of
`PiSpectrum.lean` that survives an infinite index type. -/
theorem isOpenEmbedding_comap_evalRingHom (j : ι) :
    Topology.IsOpenEmbedding (PrimeSpectrum.comap (Pi.evalRingHom R j)) :=
  IdemSplit.isOpenEmbedding_comap_of_idempotent_ker (evalRingHom_surjective j)
    (idem_isIdempotentElem j) (ker_evalRingHom j)

/-- The coordinate embedding is an open map: images of opens of `Spec (R j)` are open in
`Spec (∏ᵢRᵢ)`. -/
theorem isOpenMap_comap_evalRingHom (j : ι) :
    IsOpenMap (PrimeSpectrum.comap (Pi.evalRingHom R j)) :=
  (isOpenEmbedding_comap_evalRingHom j).isOpenMap

/-- **The coordinate pieces see the same stalk-local locus.**  Specialisation of
`IdemSplit.primeLocus_comap_preimage` to `φ = Pi.evalRingHom R j`; **no finiteness**. -/
theorem primeLocus_comap_evalRingHom_preimage {Q : ∀ (A : Type u), [CommRing A] → Prop}
    (hQ : ∀ {A A' : Type u} [CommRing A] [CommRing A'], (A ≃+* A') → Q A → Q A') (j : ι) :
    PrimeSpectrum.comap (Pi.evalRingHom R j) ⁻¹' primeLocus Q (∀ i, R i) = primeLocus Q (R j) :=
  IdemSplit.primeLocus_comap_preimage hQ (Pi.evalRingHom R j) (evalRingHom_surjective j)
    (idem_isIdempotentElem j) (ker_evalRingHom j)

/-- The regular-locus specialisation of `primeLocus_comap_evalRingHom_preimage`:
`Spec (R j) → Spec (∏ᵢRᵢ)` pulls the regular locus of the product back to the regular locus of the
factor.  **No finiteness.** -/
theorem regularLocus_comap_evalRingHom_preimage (j : ι) :
    PrimeSpectrum.comap (Pi.evalRingHom R j) ⁻¹' regularLocus (∀ i, R i) = regularLocus (R j) :=
  primeLocus_comap_evalRingHom_preimage
    (Q := fun A _ => IsRegularLocalRing A) (fun e hA => haveI := hA; _root_.IsRegularLocalRing.of_ringEquiv e) j

/-- The image of the `j`-th factor's regular locus lands inside the product's regular locus. -/
theorem image_regularLocus_subset (j : ι) :
    PrimeSpectrum.comap (Pi.evalRingHom R j) '' regularLocus (R j) ⊆ regularLocus (∀ i, R i) := by
  rw [← regularLocus_comap_evalRingHom_preimage j]
  exact Set.image_preimage_subset _ _

end PiSpec

end DartLean
