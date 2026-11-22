module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

@[expose] public section

/-! # Krull dimension is insensitive to a nil kernel

A surjective ring map whose kernel consists of nilpotents induces an *order isomorphism* on prime
spectra, hence preserves `ringKrullDim` exactly.  Mathlib has the topological half
(`PrimeSpectrum.isHomeomorph_comap`) and the one-sided bound
(`ringKrullDim_le_of_surjective`) but not the equality.

The typical use in this repo: `R ⋉ M ↠ R` (a trivial square-zero extension, or a triangular ring
`[[A, N], [0, B]] ↠ A × B`), whose kernel is the square-zero ideal.
-/

open PrimeSpectrum in
/-- **A surjection with nil kernel preserves Krull dimension.** -/
theorem ringKrullDim_eq_of_surjective_of_ker_le_nilradical {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical R) :
    ringKrullDim S = ringKrullDim R := by
  have hbij : Function.Bijective (comap f) :=
    (PrimeSpectrum.isHomeomorph_comap f (fun x => ⟨1, one_pos, by simpa using hf x⟩) hker).bijective
  have e : PrimeSpectrum S ≃o PrimeSpectrum R :=
    { toEquiv := Equiv.ofBijective (comap f) hbij
      map_rel_iff' := by
        intro a b
        change (comap f a).asIdeal ≤ (comap f b).asIdeal ↔ a.asIdeal ≤ b.asIdeal
        exact Ideal.comap_le_comap_iff_of_surjective f hf _ _ }
  exact Order.krullDim_eq_of_orderIso e

/-- **Killing an ideal contained in the nilradical does not change the Krull dimension**: the prime
spectrum of the quotient is the zero locus of the ideal, which is all of `Spec`. -/
theorem ringKrullDim_quotient_of_le_nilradical {A : Type*} [CommRing A] (I : Ideal A)
    (h : I ≤ nilradical A) : ringKrullDim (A ⧸ I) = ringKrullDim A := by
  have hz : PrimeSpectrum.zeroLocus (R := A) (I : Set A) = Set.univ :=
    (PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr (SetLike.coe_subset_coe.mpr h)
  rw [ringKrullDim_quotient]
  exact Order.krullDim_eq_of_orderIso ((Set.orderIsoOfEq _ _ hz).trans OrderIso.Set.univ)
