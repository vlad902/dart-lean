module

public import DartLean.Slop.Products.PiPrimeOrderNotJ1
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

namespace DartLean

/-! # Non-openness of the regular locus through a surjection onto an ultraproduct

`PiPrimeOrderJ1.not_isOpen_regularLocus` shows `Reg(∏ Aᵢ)` is not open (domains `Aᵢ`, primes `πᵢ`
of finite multiplicity, heights `hᵢ → ∞` along `𝒰`): the nil-germ `N` is a regular point and every
`D(g) ∋ N` contains the non-regular prime `Q_g ⊇ N`.  Everything happens inside `V(N)`, i.e. on
the ultraproduct `V = (∏ Aᵢ) ⧸ N`.  So the same holds for any ring `R` with a surjection
`ψ : R ↠ V` whose kernel dies in the stalks at the two kinds of primes used, `ψ⁻¹(N̄)` and
`ψ⁻¹(Q̄_g)` (`not_isOpen_regularLocus_of_surjective_ultra`): there `R_{ψ⁻¹ P̄} ≅ V_{P̄} ≅ (∏ Aᵢ)_P`.

The kernel condition is asked for at primes `P ⊇ N` avoiding a fixed `w` with `w ∉ Q_g` for all
`g` (e.g. `w = 1`), in the elementwise form "`a ∈ ker ψ` is killed by some `s` with
`ψ s = [t]`, `t ∉ P`". -/

namespace UltraJ1

open UPi PiPrimeOrderJ1

section Loc

variable {B C : Type*} [CommRing B] [CommRing C]

/-- `B_{φ⁻¹ Q} ≅ C_Q` when `φ` is surjective and `ker φ` dies in `B_{φ⁻¹ Q}`. -/
noncomputable def locEquiv (φ : B →+* C) (hφ : Function.Surjective φ) (Q : Ideal C) [Q.IsPrime]
    (hker : RingHom.ker φ ≤ RingHom.ker (algebraMap B (Localization.AtPrime (Q.comap φ)))) :
    Localization.AtPrime (Q.comap φ) ≃+* Localization.AtPrime Q := by
  let L := Localization.AtPrime Q
  let _ : Algebra B L := ((algebraMap C L).comp φ).toAlgebra
  have hmap : ∀ b : B, algebraMap B L b = algebraMap C L (φ b) := fun _ => rfl
  have hloc : IsLocalization (Q.comap φ).primeCompl L := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rw [hmap]
      exact IsLocalization.map_units L (⟨φ s, hs⟩ : Q.primeCompl)
    · intro z
      obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj Q.primeCompl z
      obtain ⟨b, rfl⟩ := hφ c
      obtain ⟨s, hs⟩ := hφ t.val
      have hs' : s ∈ (Q.comap φ).primeCompl := by
        change φ s ∉ Q
        rw [hs]
        exact t.property
      refine ⟨⟨b, ⟨s, hs'⟩⟩, ?_⟩
      simp only [hmap, hs]
      exact hct
    · intro x y hxy
      rw [hmap, hmap] at hxy
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q.primeCompl L).mp hxy
      obtain ⟨s, hs⟩ := hφ c.val
      have hsQ : s ∉ Q.comap φ := by
        change φ s ∉ Q
        rw [hs]
        exact c.property
      have hk : s * (x - y) ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_mul, map_sub, hs, mul_sub, hc, sub_self]
      have h0 := hker hk
      rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Q.comap φ).primeCompl] at h0
      obtain ⟨m, hm⟩ := h0
      refine ⟨m * ⟨s, hsQ⟩, ?_⟩
      simp only [Submonoid.coe_mul]
      linear_combination hm
  exact (IsLocalization.algEquiv (Q.comap φ).primeCompl
    (Localization.AtPrime (Q.comap φ)) L).toRingEquiv

/-- The converse of `NotJ2.isRegularLocalRing_comap_of_surjective`. -/
theorem isRegularLocalRing_of_comap (φ : B →+* C) (hφ : Function.Surjective φ) (Q : Ideal C)
    [Q.IsPrime]
    (hker : RingHom.ker φ ≤ RingHom.ker (algebraMap B (Localization.AtPrime (Q.comap φ))))
    [IsRegularLocalRing (Localization.AtPrime (Q.comap φ))] :
    IsRegularLocalRing (Localization.AtPrime Q) :=
  IsRegularLocalRing.of_ringEquiv (locEquiv φ hφ Q hker)

theorem isRegularLocalRing_of_eq_bot (P : Ideal C) [P.IsPrime] (h : P = ⊥) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  refine ExcellenceRulesBasic.isRegularLocalRing_of_isField ?_
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  rw [h, Ideal.mem_bot] at hx
  rw [hx, RingHom.mem_ker, map_zero]

end Loc

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]

/-- The quotient map onto the ultraproduct. -/
noncomputable abbrev mkN (𝒰 : Ultrafilter ι) : (∀ i, A i) →+* (∀ i, A i) ⧸ nilGerm (R := A) 𝒰 :=
  Ideal.Quotient.mk _

theorem map_isPrime (𝒰 : Ultrafilter ι) (P : Ideal (∀ i, A i)) [P.IsPrime]
    (hle : nilGerm (R := A) 𝒰 ≤ P) : (P.map (mkN 𝒰)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

theorem comap_map (𝒰 : Ultrafilter ι) (P : Ideal (∀ i, A i))
    (hle : nilGerm (R := A) 𝒰 ≤ P) : (P.map (mkN 𝒰)).comap (mkN 𝒰) = P := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  refine sup_eq_left.mpr fun z hz => hle ?_
  rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hz
  exact hz

variable [∀ i, IsDomain (A i)]

/-- **Transfer of "not J-1" through a surjection onto the ultraproduct.** -/
theorem not_isOpen_regularLocus_of_surjective_ultra {R : Type*} [CommRing R]
    (π : ∀ i, A i) (𝒰 : Ultrafilter ι) (hπ : ∀ i, Prime (π i))
    (hfin : ∀ i (a : A i), a ≠ 0 → FiniteMultiplicity (π i) a)
    {h : ι → ℕ} (htail : ∀ n : ℕ, {i | n ≤ h i} ∈ 𝒰)
    (ψ : R →+* (∀ i, A i) ⧸ nilGerm (R := A) 𝒰) (hψ : Function.Surjective ψ)
    (w : ∀ i, A i) (hw : ∀ g, w ∉ Q π 𝒰 g)
    (hker : ∀ P : Ideal (∀ i, A i), P.IsPrime → nilGerm (R := A) 𝒰 ≤ P → w ∉ P →
      ∀ a : R, ψ a = 0 → ∃ (s : R) (t : ∀ i, A i), ψ s = mkN 𝒰 t ∧ t ∉ P ∧ s * a = 0) :
    ¬ IsOpen (regularLocus R) := by
  intro hopen
  -- the kernel dies at `ψ⁻¹(P̄)` for the relevant `P`
  have hdie : ∀ (P : Ideal (∀ i, A i)) [P.IsPrime] (hle : nilGerm (R := A) 𝒰 ≤ P), w ∉ P →
      ∀ [((P.map (mkN 𝒰)).comap ψ).IsPrime],
      RingHom.ker ψ ≤ RingHom.ker (algebraMap R (Localization.AtPrime ((P.map (mkN 𝒰)).comap ψ))) := by
    intro P hP hle hwP _ a ha
    obtain ⟨s, t, hst, htP, hsa⟩ := hker P hP hle hwP a ha
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff ((P.map (mkN 𝒰)).comap ψ).primeCompl]
    refine ⟨⟨s, fun hs => htP ?_⟩, hsa⟩
    have : t ∈ (P.map (mkN 𝒰)).comap (mkN 𝒰) := by
      rw [Ideal.mem_comap, ← hst]; exact hs
    rwa [comap_map 𝒰 P hle] at this
  -- Step 1: the nil-germ point is regular
  have hNp : (nilGerm (R := A) 𝒰).IsPrime := nilGerm_isPrime _
  have hNbar := map_isPrime 𝒰 (nilGerm (R := A) 𝒰) le_rfl
  have hwN : w ∉ nilGerm (R := A) 𝒰 := fun hw' => hw 1 (nilGerm_le_Q 1 hw')
  have hNbot : (nilGerm (R := A) 𝒰).map (mkN 𝒰) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  have hNreg := isRegularLocalRing_of_eq_bot _ hNbot
  have hPNp : (((nilGerm (R := A) 𝒰).map (mkN 𝒰)).comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have hPN : (⟨_, hPNp⟩ : PrimeSpectrum R) ∈ regularLocus R :=
    NotJ2.isRegularLocalRing_comap_of_surjective ψ hψ _ _ rfl
      (hdie (nilGerm (R := A) 𝒰) le_rfl hwN)
  -- Step 2: a basic open neighbourhood inside the regular locus
  obtain ⟨v, hv, hmemv, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPN hopen
  obtain ⟨f, rfl⟩ := hv
  have hfN : ψ f ∉ (nilGerm (R := A) 𝒰).map (mkN 𝒰) := by
    simpa [PrimeSpectrum.mem_basicOpen] using hmemv
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ψ f)
  have hgN : g ∉ nilGerm (R := A) 𝒰 := fun hg' =>
    hfN (hg ▸ Ideal.mem_map_of_mem _ hg')
  -- Step 3: the non-regular prime `Q_g`
  have hQp := Q_isPrime (𝒰 := 𝒰) hπ g
  have hQle : nilGerm (R := A) 𝒰 ≤ Q π 𝒰 g := nilGerm_le_Q g
  have hQbar := map_isPrime 𝒰 (Q π 𝒰 g) hQle
  have hP'p : (((Q π 𝒰 g).map (mkN 𝒰)).comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have hfP' : (⟨_, hP'p⟩ : PrimeSpectrum R) ∈
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) := by
    have hiff : (⟨_, hP'p⟩ : PrimeSpectrum R) ∈
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ↔
        f ∉ Ideal.comap ψ (Ideal.map (mkN 𝒰) (Q π 𝒰 g)) :=
      PrimeSpectrum.mem_basicOpen f _
    rw [hiff, Ideal.mem_comap]
    intro hmem
    have : g ∈ ((Q π 𝒰 g).map (mkN 𝒰)).comap (mkN 𝒰) := by
      rw [Ideal.mem_comap]; change Ideal.Quotient.mk _ g ∈ _; rw [hg]; exact hmem
    rw [comap_map 𝒰 _ hQle] at this
    exact notMem_Q_self hfin hgN this
  have hreg1 : IsRegularLocalRing
      (Localization.AtPrime (((Q π 𝒰 g).map (mkN 𝒰)).comap ψ)) := hsub hfP'
  have hreg2 : IsRegularLocalRing (Localization.AtPrime ((Q π 𝒰 g).map (mkN 𝒰))) :=
    isRegularLocalRing_of_comap ψ hψ _ (hdie (Q π 𝒰 g) hQle (hw g))
  have hreg3 : IsRegularLocalRing (Localization.AtPrime (Q π 𝒰 g)) := by
    have hc : ((Q π 𝒰 g).map (mkN 𝒰)).comap (mkN 𝒰) = Q π 𝒰 g := comap_map 𝒰 _ hQle
    refine NotJ2.isRegularLocalRing_comap_of_surjective (mkN 𝒰) Ideal.Quotient.mk_surjective
      _ _ hc ?_
    intro a ha
    rw [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] at ha
    exact algebraMap_eq_zero_of_mem_nilGerm (Q π 𝒰 g) hQle ha
  exact not_isNoetherianRing_localization_of_deep (Q π 𝒰 g) hQle
    (uElt_mem_Q hπ htail g) (dElt_deep htail g) (dElt_ne_zero_in_stalk hπ g) inferInstance

end UltraJ1

end DartLean
