module

public import DartLean.Slop.RingProperties.P_142.Def

@[expose] public section

universe u

namespace DartLean

/-! # A dense singular locus refutes J-0

`P_142` (J-0) asks for a **nonempty open** subset of `Spec R` inside the regular locus.  The
cheapest way to refute it, when the regular locus is small but not empty (so that
`not_P_142_of_regularLocus_eq_empty` in `DartLean/Slop/Excellence/ArtinianNotJ0.lean` does not apply), is to
show that the *singular* locus is dense: every nonempty basic open contains a singular point.

Since `D(f)` for `f ≠ 0` ranges over a basis of the nonempty opens of `Spec R` when `R` is
reduced, the hypothesis below — "for every `f ≠ 0` there is a singular prime avoiding `f`" — is
exactly density of the singular locus, and it is usually a one-line consequence of a concrete
description of the closed points.  (It is used for DART's `RING_000131`, whose singular locus is
*all* the closed points.)

Note the `f ≠ 0` hypothesis is what makes this usable: for `f = 0`, `D(f) = ∅`. -/

/-- **A dense singular locus refutes `PROP_000142` (J-0).**

If for every nonzero `f : R` there is a prime `q` with `f ∉ q` and `R_q` not regular, then no
nonempty open subset of `Spec R` is contained in the regular locus. -/
theorem not_P_142_of_dense_singular (R : Type u) [CommRing R]
    (hsing : ∀ f : R, f ≠ 0 → ∃ q : PrimeSpectrum R, f ∉ q.asIdeal ∧ q ∉ regularLocus R) :
    ¬ P_142 R := by
  rintro ⟨hcomm, U, hopen, ⟨p, hp⟩, hsub⟩
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff U).mp hopen
  have hpc : ¬ (s ⊆ p.asIdeal) := by
    intro hc
    have hpU : p ∈ Uᶜ := by
      rw [hs]
      exact (PrimeSpectrum.mem_zeroLocus p s).mpr hc
    exact hpU hp
  obtain ⟨f, hfs, hfp⟩ := Set.not_subset.mp hpc
  have hf0 : f ≠ 0 := fun h => hfp (h ▸ p.asIdeal.zero_mem)
  obtain ⟨q, hq1, hq2⟩ := hsing f hf0
  refine hq2 (hsub ?_)
  by_contra hc
  have hqz : q ∈ PrimeSpectrum.zeroLocus s := by rw [← hs]; exact hc
  exact hq1 ((PrimeSpectrum.mem_zeroLocus q s).mp hqz hfs)

end DartLean
