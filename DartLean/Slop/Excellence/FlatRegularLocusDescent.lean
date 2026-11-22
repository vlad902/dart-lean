module

public import DartLean.Slop.Excellence.RegularFibreCriterion
public import DartLean.Slop.Excellence.RegularLocusCriterion

@[expose] public section

universe u

open IsLocalRing

open scoped TensorProduct

namespace DartLean

/-!
# Closedness of the singular locus descends along flat maps with regular fibres

Let `C → N` be a flat map of Noetherian rings whose fibres `κ(𝔭) ⊗[C] N` are regular rings.
Then, for a prime `𝔭` of `C`:

* `isRegularLocalRing_atPrime_of_flat_of_fiber` (**ascent**, Stacks Algebra 10.112.8):
  if `C_𝔭` is regular, so is `N_𝔮` for every `𝔮` over `𝔭`;
* `isRegularLocalRing_atPrime_of_minimal_of_flat_of_fiber` (**descent**): if `𝔮` is a *minimal*
  prime of `𝔭 N` lying over `𝔭` and `N_𝔮` is regular, so is `C_𝔭`.  This avoids the general
  homological descent theorem (Matsumura 23.7 (i)): at such a `𝔮` the closed fibre
  `N_𝔮 ⧸ 𝔭 N_𝔮` is a zero-dimensional regular local ring, i.e. a field, so `𝔪_{C_𝔭} N_𝔮 = 𝔪_{N_𝔮}`
  and the unramified descent `isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal` applies.

`isClosed_compl_regularLocus_of_flat_of_fiber` globalizes this over a **finite, jointly surjective
family** of such maps `C → Nᵢ`: if every `Nᵢ` is J-1 then so is `C`.  The singular locus of `C`
is the finite union of the closed sets `V(𝔮 ∩ C)`, `𝔮` running over the minimal primes of the
(closed) singular loci of the `Nᵢ`.  This is the descent step of the proof that a semilocal G-ring
is J-2 (Matsumura, *Commutative Ring Theory*, p. 260; EGA IV 7.8.3), in which the `Nᵢ` are the
base changes of the completions of the local rings at the finitely many maximal ideals; it is a
substitute for the submersivity of `Spec` of a faithfully flat map.
-/

section Pointwise

/-- **Ascent of regularity at a point along a flat map with regular fibre** (Stacks Algebra
Lemma 10.112.8): if `C → N` is flat, `κ(𝔭) ⊗[C] N` is regular, `𝔮` lies over `𝔭` and `C_𝔭` is a
regular local ring, then `N_𝔮` is a regular local ring. -/
theorem isRegularLocalRing_atPrime_of_flat_of_fiber {C N : Type u} [CommRing C] [CommRing N]
    [Algebra C N] [Module.Flat C N] [IsNoetherianRing N]
    (P : Ideal C) [P.IsPrime] (hfib : IsRegularRing (P.ResidueField ⊗[C] N))
    (Q : Ideal N) [Q.IsPrime] [Q.LiesOver P] (hP : IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Localization.AtPrime.algebraOfLiesOver P Q
  have halg : algebraMap (Localization.AtPrime P) (Localization.AtPrime Q) =
      Localization.localRingHom P Q (algebraMap C N) Ideal.LiesOver.over :=
    Localization.AtPrime.algebraMap_eq P Q
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
    rw [halg]
    exact Localization.isLocalHom_localRingHom P Q (algebraMap C N) Ideal.LiesOver.over
  have hmap : (maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) =
      P.map (algebraMap C (Localization.AtPrime Q)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  have hfibre : IsRegularLocalRing (Localization.AtPrime Q ⧸
      (maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q))) := by
    rw [hmap]
    exact isRegularLocalRing_quotient_of_isRegularRing_fiber C N P hfib Q
  exact TauCeti.IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal
    (R := Localization.AtPrime P) (S := Localization.AtPrime Q)

/-- **Descent of regularity at a point along a flat map with regular fibre, at a minimal prime of
the fibre.**  If `C → N` is flat, `κ(𝔭) ⊗[C] N` is regular, `𝔮` is a minimal prime of `𝔭 N`
lying over `𝔭`, and `N_𝔮` is a regular local ring, then `C_𝔭` is a regular local ring.

The closed fibre `N_𝔮 ⧸ 𝔭 N_𝔮` is a regular local ring, hence a domain, hence `𝔭 N_𝔮` is a prime;
its contraction to `N` lies between `𝔭 N` and `𝔮`, so equals `𝔮` by minimality, and therefore
`𝔭 N_𝔮 = 𝔮 N_𝔮 = 𝔪_{N_𝔮}`.  Now `C_𝔭 → N_𝔮` is a faithfully flat local map with field closed
fibre, and `isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal` descends regularity. -/
theorem isRegularLocalRing_atPrime_of_minimal_of_flat_of_fiber {C N : Type u} [CommRing C]
    [CommRing N] [Algebra C N] [Module.Flat C N] [IsNoetherianRing N]
    (P : Ideal C) [P.IsPrime] (hfib : IsRegularRing (P.ResidueField ⊗[C] N))
    (Q : Ideal N) [Q.IsPrime] [Q.LiesOver P] (hmin : Q ∈ (P.map (algebraMap C N)).minimalPrimes)
    (hQ : IsRegularLocalRing (Localization.AtPrime Q)) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Localization.AtPrime.algebraOfLiesOver P Q
  have halg : algebraMap (Localization.AtPrime P) (Localization.AtPrime Q) =
      Localization.localRingHom P Q (algebraMap C N) Ideal.LiesOver.over :=
    Localization.AtPrime.algebraMap_eq P Q
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
    rw [halg]
    exact Localization.isLocalHom_localRingHom P Q (algebraMap C N) Ideal.LiesOver.over
  have hmap : (maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) =
      P.map (algebraMap C (Localization.AtPrime Q)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  set I : Ideal (Localization.AtPrime Q) := P.map (algebraMap C (Localization.AtPrime Q)) with hI
  have hfibre : IsRegularLocalRing (Localization.AtPrime Q ⧸ I) :=
    isRegularLocalRing_quotient_of_isRegularRing_fiber C N P hfib Q
  have : IsDomain (Localization.AtPrime Q ⧸ I) := isDomain_of_isRegularLocalRing _
  have hIprime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  -- the contraction of `I` to `N` is `Q`
  set J : Ideal N := I.comap (algebraMap N (Localization.AtPrime Q)) with hJ
  have hJprime : J.IsPrime := Ideal.comap_isPrime _ _
  have hPJ : P.map (algebraMap C N) ≤ J := by
    rw [hJ, ← Ideal.map_le_iff_le_comap, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hJQ : J ≤ Q := by
    have hle : I ≤ maximalIdeal (Localization.AtPrime Q) := le_maximalIdeal hIprime.ne_top
    calc J ≤ (maximalIdeal (Localization.AtPrime Q)).comap
          (algebraMap N (Localization.AtPrime Q)) := Ideal.comap_mono hle
      _ = Q := by rw [← Ideal.under_def]; exact Localization.AtPrime.under_maximalIdeal
  have hJeq : J = Q := le_antisymm hJQ (hmin.2 ⟨hJprime, hPJ⟩ hJQ)
  have hImax : I = maximalIdeal (Localization.AtPrime Q) := by
    rw [← IsLocalization.map_under Q.primeCompl (Localization.AtPrime Q) I, Ideal.under_def,
      ← hJ, hJeq,
      Localization.AtPrime.map_eq_maximalIdeal]
  have : Module.FaithfullyFlat (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact TauCeti.IsRegularLocalRing.of_faithfullyFlat (R := Localization.AtPrime P)
    (S := Localization.AtPrime Q)

/-- Every prime `𝔮₀` of `N` over `𝔭` contains a prime `𝔮` which is minimal over `𝔭 N` and still
lies over `𝔭`. -/
theorem exists_minimalPrimes_liesOver {C N : Type u} [CommRing C] [CommRing N] [Algebra C N]
    (P : Ideal C) (Q₀ : Ideal N) [Q₀.IsPrime] [Q₀.LiesOver P] :
    ∃ Q ∈ (P.map (algebraMap C N)).minimalPrimes, Q ≤ Q₀ ∧ Q.LiesOver P := by
  have hle : P.map (algebraMap C N) ≤ Q₀ := by
    rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← Ideal.over_def Q₀ P]
  obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨Q, hQmin, hQle, ⟨le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.under_def, ← Ideal.map_le_iff_le_comap]
    exact hQmin.1.2
  · rw [Ideal.over_def Q₀ P, Ideal.under_def, Ideal.under_def]
    exact Ideal.comap_mono hQle

end Pointwise

section Global

/-- **J-1 descends along a finite jointly surjective family of flat maps with regular fibres.**

Let `C` be a ring and `C → Nᵢ` (`i` in a finite type `ι`) flat maps to Noetherian rings such that

* every fibre `κ(𝔭) ⊗[C] Nᵢ` is a regular ring,
* every prime of `C` lies under a prime of some `Nᵢ`,
* every `Nᵢ` has closed singular locus.

Then the singular locus of `C` is closed.  It is the finite union over `i` and over the minimal
primes `𝔮` of the singular locus of `Nᵢ` of the closed sets `V(𝔮 ∩ C)`: each `𝔮 ∩ C` is singular
by ascent, and a specialization of a singular point is singular (`isRegularLocalRing_atPrime_of_le`);
conversely a singular `𝔭` has, over it, a minimal prime of `𝔭 Nᵢ` which is singular by descent. -/
theorem isClosed_compl_regularLocus_of_flat_of_fiber (C : Type u) [CommRing C]
    {ι : Type*} [Finite ι] (N : ι → Type u) [∀ i, CommRing (N i)] [∀ i, Algebra C (N i)]
    [∀ i, Module.Flat C (N i)] [∀ i, IsNoetherianRing (N i)]
    (hfib : ∀ i (P : Ideal C) [P.IsPrime], IsRegularRing (P.ResidueField ⊗[C] N i))
    (hsurj : ∀ P : Ideal C, P.IsPrime → ∃ i, ∃ Q : Ideal (N i), Q.IsPrime ∧ Q.LiesOver P)
    (hJ1 : ∀ i, IsClosed (regularLocus (N i))ᶜ) :
    IsClosed (regularLocus C)ᶜ := by
  classical
  -- the singular locus of `Nᵢ` is cut out by its vanishing ideal
  set K : ∀ i, Ideal (N i) := fun i ↦ PrimeSpectrum.vanishingIdeal (regularLocus (N i))ᶜ with hK
  have hKmem : ∀ i (q : Ideal (N i)) (hq : q.IsPrime), K i ≤ q →
      (⟨q, hq⟩ : PrimeSpectrum (N i)) ∈ (regularLocus (N i))ᶜ := by
    intro i q hq hle
    have hcl := (hJ1 i).closure_eq
    rw [← hcl, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hle
  have key : (regularLocus C)ᶜ = ⋃ i, ⋃ q ∈ (K i).minimalPrimes,
      PrimeSpectrum.zeroLocus (q.comap (algebraMap C (N i)) : Set C) := by
    ext P
    simp only [Set.mem_compl_iff, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      exists_prop]
    constructor
    · intro hP
      obtain ⟨i, Q₀, hQ₀, hlo⟩ := hsurj P.asIdeal P.isPrime
      obtain ⟨Q, hQmin, -, hQlo⟩ := exists_minimalPrimes_liesOver (N := N i) P.asIdeal Q₀
      have hQprime : Q.IsPrime := hQmin.1.1
      have hQsing : (⟨Q, hQprime⟩ : PrimeSpectrum (N i)) ∈ (regularLocus (N i))ᶜ := by
        intro hreg
        exact hP (isRegularLocalRing_atPrime_of_minimal_of_flat_of_fiber P.asIdeal
          (hfib i P.asIdeal) Q hQmin hreg)
      have hKQ : K i ≤ Q := by
        intro f hf
        exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ hQsing
      obtain ⟨q, hqmin, hqQ⟩ := Ideal.exists_minimalPrimes_le hKQ
      refine ⟨i, q, hqmin, ?_⟩
      calc q.comap (algebraMap C (N i)) ≤ Q.comap (algebraMap C (N i)) := Ideal.comap_mono hqQ
        _ = P.asIdeal := (Ideal.over_def Q P.asIdeal).symm
    · rintro ⟨i, q, hqmin, hle⟩ hP
      have hqprime : q.IsPrime := hqmin.1.1
      have hqsing := hKmem i q hqprime hqmin.1.2
      have hpprime : (q.comap (algebraMap C (N i))).IsPrime := Ideal.comap_isPrime _ _
      have : q.LiesOver (q.comap (algebraMap C (N i))) := ⟨rfl⟩
      apply hqsing
      exact isRegularLocalRing_atPrime_of_flat_of_fiber _ (hfib i _) q
        (isRegularLocalRing_atPrime_of_le hle hP)
  rw [key]
  exact isClosed_iUnion_of_finite fun i ↦
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (N i) (K i)).isClosed_biUnion
      fun _ _ ↦ PrimeSpectrum.isClosed_zeroLocus _

end Global

end DartLean
