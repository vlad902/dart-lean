module

public import DartLean.Slop.Dimension.PiValuationNotCatenary

@[expose] public section

namespace DartLean

/-! # The no-cover (non-catenary) obstruction descends to quotients

If `p < q` are primes of `R` containing an ideal `I`, and no prime in `[p, q)` is covered by `q`,
the same holds for their images in `Spec (R ⧸ I)` (`noCover_quotient`): `Spec (R ⧸ I)` is the
closed set `V(I) ⊆ Spec R`, and `V(I)` is an up-set, so it contains every prime between `p` and
`q`.  Combined with `PiValCat` this yields the obstruction on the **ultraproduct**
`(∏ Aᵢ) ⧸ nilGerm 𝒰` (`PiValCat.exists_noCover_ultra`), which then pulls back along any surjection
onto the ultraproduct (`noCover_comap`) — e.g. from rings that only map onto an ultraproduct, not
onto the full product. -/

theorem noCover_quotient {R : Type*} [CommRing R] (I : Ideal R) {p q : PrimeSpectrum R}
    (hI : I ≤ p.asIdeal) (hpq : p < q) (h : ∀ r, p ≤ r → r < q → ∃ r', r < r' ∧ r' < q) :
    ∃ p' q' : PrimeSpectrum (R ⧸ I), p' < q' ∧
      ∀ r, p' ≤ r → r < q' → ∃ r', r < r' ∧ r' < q' := by
  set f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hiff : ∀ a b : PrimeSpectrum (R ⧸ I),
      PrimeSpectrum.comap f a ≤ PrimeSpectrum.comap f b ↔ a ≤ b := fun a b =>
    Ideal.comap_le_comap_iff_of_surjective f hf a.asIdeal b.asIdeal
  have hlt : ∀ a b : PrimeSpectrum (R ⧸ I),
      PrimeSpectrum.comap f a < PrimeSpectrum.comap f b ↔ a < b := fun a b => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hiff, hiff]
  have hrange : ∀ r : PrimeSpectrum R, I ≤ r.asIdeal → r ∈ Set.range (PrimeSpectrum.comap f) := by
    intro r hr
    rw [range_comap_of_surjective (f := f) (hf := hf)]
    intro x hx
    exact hr (by rwa [Ideal.mk_ker] at hx)
  obtain ⟨p', hp'⟩ := hrange p hI
  obtain ⟨q', hq'⟩ := hrange q (hI.trans hpq.le)
  refine ⟨p', q', (hlt _ _).mp (by rw [hp', hq']; exact hpq), fun r hpr hrq => ?_⟩
  have h1 : p ≤ PrimeSpectrum.comap f r := by rw [← hp']; exact (hiff _ _).mpr hpr
  have h2 : PrimeSpectrum.comap f r < q := by rw [← hq']; exact (hlt _ _).mpr hrq
  obtain ⟨r', hr1, hr2⟩ := h _ h1 h2
  obtain ⟨r'', rfl⟩ := hrange r' (hI.trans (h1.trans hr1.le))
  refine ⟨r'', (hlt _ _).mp hr1, (hlt _ _).mp ?_⟩
  rw [hq']; exact hr2

namespace PiValCat

open UPi PiPrimeOrderJ1

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]

/-- **The ultraproduct `(∏ Aᵢ) ⧸ nilGerm 𝒰` is not catenary**, in the strong no-cover form. -/
theorem exists_noCover_ultra (π : ∀ i, A i) (𝒰 : Ultrafilter ι) (hπ : ∀ i, Prime (π i))
    (hfin : ∀ i (a : A i), a ≠ 0 → FiniteMultiplicity (π i) a)
    (hval : ∀ i (a b : A i), a ∣ b ∨ b ∣ a) {h : ι → ℕ} (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰) :
    ∃ p q : PrimeSpectrum ((∀ i, A i) ⧸ nilGerm (R := A) 𝒰), p < q ∧
      ∀ r, p ≤ r → r < q → ∃ r', r < r' ∧ r' < q := by
  have hP := Qe_isPrime (𝒰 := 𝒰) hπ (htail 1)
  have hQ := Qe_isPrime (𝒰 := 𝒰) (e := fun _ => 1) hπ
    (by simp only [le_refl, Set.ofPred_true]; exact Filter.univ_mem)
  refine noCover_quotient (nilGerm (R := A) 𝒰) (p := ⟨Qe π 𝒰 h, hP⟩)
    (q := ⟨Qe π 𝒰 (fun _ => 1), hQ⟩) (nilGerm_le_Qe h) ?_ fun r hpr hrq => ?_
  · change Qe π 𝒰 h < Qe π 𝒰 (fun _ => 1)
    refine lt_of_le_of_ne (Qe_le_Qe_one (htail 1)) fun heq => ?_
    exact pow_notMem_Qe hπ (htail 1) (heq ▸ pow_mem_Qe_one hπ htail)
  · have hrN : nilGerm (R := A) 𝒰 ≤ r.asIdeal := (nilGerm_le_Qe h).trans hpr
    obtain ⟨g, hg1, h1, h2⟩ := exists_between_Qe_one hπ hfin hval hrN hrq
    exact ⟨⟨Qe π 𝒰 g, Qe_isPrime hπ hg1⟩, h1, h2⟩

end PiValCat

end DartLean
