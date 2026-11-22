module

public import DartLean.Slop.Completion.CompletionQuotient
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

namespace DartLean

universe u

open TensorProduct IsLocalRing

/-! # Adic completion of a semilocal ring as a product, and the general case of Stacks 07N9

This file finishes the second of the three ingredients of Grothendieck's theorem that a complete
Noetherian local ring is a G-ring (Stacks [07PS](https://stacks.math.columbia.edu/tag/07PS)); the
assembly is in `DartLean/Slop/Excellence/GeomRegularFibre.lean`.  The local case was done in
`DartLean/Slop/Completion/CompletionQuotient.lean` (`DartLean.tensorEquivLocal`); here we remove the
hypothesis that the finite algebra `B` is local.

## Main results

* `SemilocalPi.ker_piQuotHom` / `SemilocalPi.piQuotHom_surjective` — **the semilocal Chinese
  remainder theorem in localized form**: for a Noetherian ring `A` with finitely many maximal
  ideals and an ideal `I` such that every prime of `A` containing `I` is maximal, the canonical map
  `A → ∏_{𝔭 maximal} A_𝔭 ⧸ I A_𝔭` is surjective with kernel `I`, i.e. `A ⧸ I ≅ ∏_𝔭 A_𝔭 ⧸ I A_𝔭`.
  This is the finite-level heart of everything below (the "Artinian ring is a product of local
  rings" step of Stacks 07N9, in a form indexed by `MaximalSpectrum A` rather than by
  `MaximalSpectrum (A ⧸ I)`).
* `AdicCompletionPi.bijective_of_level` — a general transfer principle: a family of ring maps
  `f i : A →+* C i` with `I·C i ≤ K i` induces `A^∧ → ∏ᵢ (C i)^∧`, and this is bijective as soon
  as it is bijective on every finite level `A ⧸ Iⁿ → ∏ᵢ C i ⧸ (K i)ⁿ`.
* `finite_maximalSpectrum` — a finite algebra over a Noetherian local ring is semilocal.
* `adicCompletionEquivPi` — for `B` a finite algebra over a Noetherian local ring `R` with maximal
  ideal `𝔪`, the `𝔪B`-adic completion of `B` is the product, over the (finitely many) maximal
  ideals `𝔭` of `B`, of the completions of `B_𝔭` at its maximal ideal.
* `tensorRingEquivPi` / `tensorEquivPi` — **the general case of Stacks
  [07N9](https://stacks.math.columbia.edu/tag/07N9)** (Algebra Lemma 10.97.8):
  `R^∧ ⊗[R] B ≃ₐ[R] ∏_{𝔭 ∈ MaxSpec B} (B_𝔭)^∧`.
* `equivPiOfIsAdicComplete` — **Stacks [0325](https://stacks.math.columbia.edu/tag/0325)**
  (Algebra Lemma 10.160.2): a finite algebra over a Noetherian *complete* local ring is a product
  of Noetherian complete local rings, `B ≃ₐ[R] ∏_𝔭 (B_𝔭)^∧`.

Note the tag corrections: 0325 is Algebra **10.160.2** ("`R` Noetherian complete local, `R → S`
finite ⟹ `S` is a product of Noetherian complete local rings"), *not* the free-standing statement
"a Noetherian complete semilocal ring is a finite product of complete local rings" that an earlier
draft of this documentation attributed to it (0325 itself lives as
`DartLean.isAdicComplete_quotient` in `DartLean/Slop/Excellence/GeomRegularFibre.lean`, not here); and 07N9 is stated
in Stacks for an arbitrary Noetherian `R` and a prime `𝔭`, the local case being the substance.
-/

/-! ### Adic completion versus finite products, levelwise -/

namespace AdicCompletionPi

variable {A : Type*} [CommRing A] {ι : Type*} {C : ι → Type*} [∀ i, CommRing (C i)]
  {I : Ideal A} {K : ∀ i, Ideal (C i)} (f : ∀ i, A →+* C i) (h : ∀ i, (I.map (f i)) ≤ K i)

/-- Level `n` of the comparison map between the `I`-adic completion of `A` and the product of the
`K i`-adic completions of the `C i`. -/
def level (n : ℕ) :
    (A ⧸ ((I ^ n) • (⊤ : Ideal A))) →+* ∀ i, (C i ⧸ ((K i ^ n) • (⊤ : Ideal (C i)))) :=
  RingHom.pi fun i ↦ AdicCompletionMap.level (f i) (h i) n

@[simp]
theorem level_apply (n : ℕ) (x : A ⧸ ((I ^ n) • (⊤ : Ideal A))) (i : ι) :
    level f h n x i = AdicCompletionMap.level (f i) (h i) n x := rfl

/-- The comparison map between the `I`-adic completion of `A` and the product of the `K i`-adic
completions of the `C i`. -/
noncomputable def hom : AdicCompletion I A →+* ∀ i, AdicCompletion (K i) (C i) :=
  RingHom.pi fun i ↦ AdicCompletionMap.ringHom (f i) (h i)

@[simp]
theorem hom_apply_val (x : AdicCompletion I A) (i : ι) (n : ℕ) :
    (hom f h x i).val n = AdicCompletionMap.level (f i) (h i) n (x.val n) := rfl

/-- **Adic completion commutes with a levelwise product decomposition.**  If every level
`A ⧸ Iⁿ → ∏ᵢ C i ⧸ (K i)ⁿ` of the comparison map is bijective, then so is the induced map on the
completions.  (Products commute with inverse limits; no finiteness of `ι` is needed.) -/
theorem bijective_of_level (hlev : ∀ n, Function.Bijective (level f h n)) :
    Function.Bijective (hom f h) := by
  constructor
  · intro x y hxy
    refine AdicCompletion.ext fun n ↦ (hlev n).1 ?_
    funext i
    exact congrArg (fun z : AdicCompletion (K i) (C i) ↦ z.val n) (congrFun hxy i)
  · intro y
    have key : ∀ n : ℕ, ∃ x : A ⧸ ((I ^ n) • (⊤ : Ideal A)),
        ∀ i, AdicCompletionMap.level (f i) (h i) n x = (y i).val n := by
      intro n
      obtain ⟨x, hx⟩ := (hlev n).2 (fun i ↦ (y i).val n)
      exact ⟨x, fun i ↦ congrFun hx i⟩
    choose x hx using key
    have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
        AdicCompletion.transitionMap I A hmn (x n) = x m := by
      intro m n hmn
      refine (hlev m).1 ?_
      funext i
      change AdicCompletionMap.level (f i) (h i) m _ = AdicCompletionMap.level (f i) (h i) m _
      rw [← AdicCompletionMap.transitionMap_level (f i) (h i) hmn, hx n i, (y i).property hmn,
        hx m i]
    exact ⟨⟨x, hcompat⟩, funext fun i ↦ AdicCompletion.ext fun n ↦ hx n i⟩

end AdicCompletionPi

/-! ### The semilocal Chinese remainder theorem, in localized form -/

namespace SemilocalPi

variable {A : Type u} [CommRing A]

variable (A) in
/-- The intersection of all maximal ideals of `A` (the Jacobson radical). -/
def jacInf : Ideal A := ⨅ i : MaximalSpectrum A, i.asIdeal

theorem jacInf_le (i : MaximalSpectrum A) : jacInf A ≤ i.asIdeal := iInf_le _ i

/-- If every prime of `A` containing `I` is maximal, then `A ⧸ I` has Krull dimension zero. -/
theorem krullDimLE_zero_quotient (I : Ideal A)
    (hmax : ∀ P : Ideal A, P.IsPrime → I ≤ P → P.IsMaximal) : Ring.KrullDimLE 0 (A ⧸ I) := by
  refine Ring.krullDimLE_zero_iff.mpr fun J hJ ↦ ?_
  have hcomap : (J.comap (algebraMap A (A ⧸ I))).IsPrime := hJ.comap _
  have hle : I ≤ J.comap (algebraMap A (A ⧸ I)) := by
    intro a ha
    change (algebraMap A (A ⧸ I)) a ∈ J
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact J.zero_mem
  have hJm : (J.comap (algebraMap A (A ⧸ I))).IsMaximal := hmax _ hcomap hle
  have hfs : Function.Surjective (algebraMap A (A ⧸ I)) := by
    rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A (A ⧸ I))
    (RingHom.isIntegral_of_surjective (algebraMap A (A ⧸ I)) hfs) J hJm

/-- Under the same hypothesis, `A ⧸ I` is Artinian (for `A` Noetherian). -/
theorem isArtinianRing_quotient [IsNoetherianRing A] (I : Ideal A)
    (hmax : ∀ P : Ideal A, P.IsPrime → I ≤ P → P.IsMaximal) : IsArtinianRing (A ⧸ I) :=
  have := krullDimLE_zero_quotient I hmax
  IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

variable [IsNoetherianRing A] [Finite (MaximalSpectrum A)]

/-- **A separating family.**  For each maximal ideal `i` there is an element `s i ∉ i` with
`s i * s j ∈ I` whenever `i ≠ j`.  (This is what makes the kernels of the localization maps
pairwise comaximal.) -/
theorem exists_separating (I : Ideal A)
    (hmax : ∀ P : Ideal A, P.IsPrime → I ≤ P → P.IsMaximal) :
    ∃ s : MaximalSpectrum A → A, (∀ i, s i ∉ i.asIdeal) ∧ ∀ i j, i ≠ j → s i * s j ∈ I := by
  classical
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  have hrad : jacInf A ≤ I.radical := by
    rw [Ideal.radical_eq_sInf I]
    exact le_sInf fun P hP ↦ jacInf_le ⟨P, hmax P hP.2 hP.1⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have hw : ∀ i j : MaximalSpectrum A, ∃ b : A, (i ≠ j → b ∈ j.asIdeal) ∧ 1 - b ∈ i.asIdeal := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, fun h ↦ absurd hij h, by simp⟩
    · obtain ⟨a, ha, b, hb, hab⟩ :=
        Ideal.isCoprime_iff_exists.mp (MaximalSpectrum.isCoprime_of_ne hij)
      refine ⟨b, fun _ ↦ hb, ?_⟩
      have h1 : (1 : A) - b = a := by rw [← hab]; ring
      rw [h1]; exact ha
  choose w hw1 hw2 using hw
  have hy_mem : ∀ i j : MaximalSpectrum A, i ≠ j → (∏ l, w i l) ∈ j.asIdeal := by
    intro i j hij
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    exact Ideal.mul_mem_left _ _ (hw1 i j hij)
  have hy_unit : ∀ i : MaximalSpectrum A, (∏ l, w i l) ∉ i.asIdeal := by
    intro i hmem
    have hfield := i.isMaximal
    have h1 : (Ideal.Quotient.mk i.asIdeal) (∏ l, w i l) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have h2 : (Ideal.Quotient.mk i.asIdeal) (1 - w i j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (hw2 i j)
      rw [map_sub, map_one, sub_eq_zero] at h2
      exact h2.symm
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem] at h1
    exact zero_ne_one h1
  refine ⟨fun i ↦ (∏ l, w i l) ^ N, fun i hmem ↦ ?_, fun i j hij ↦ ?_⟩
  · exact hy_unit i (i.isMaximal.isPrime.mem_of_pow_mem N hmem)
  · have hmul : (∏ l, w i l) * (∏ l, w j l) ∈ jacInf A := by
      refine Ideal.mem_iInf.2 fun m ↦ ?_
      by_cases hmi : m = i
      · subst hmi
        exact Ideal.mul_mem_left _ _ (hy_mem j m (Ne.symm hij))
      · exact Ideal.mul_mem_right _ _ (hy_mem i m fun hh ↦ hmi hh.symm)
    have h3 := Ideal.pow_mem_pow hmul N
    rw [mul_pow] at h3
    exact hN h3

variable (A) in
/-- The canonical map from `A` to the product, over all maximal ideals `𝔭`, of `A_𝔭 ⧸ I A_𝔭`. -/
noncomputable def piQuotHom (I : Ideal A) :
    A →+* ∀ i : MaximalSpectrum A,
      (Localization.AtPrime i.asIdeal) ⧸
        (I.map (algebraMap A (Localization.AtPrime i.asIdeal))) :=
  RingHom.pi fun _i ↦ (Ideal.Quotient.mk _).comp (algebraMap A _)

omit [IsNoetherianRing A] [Finite (MaximalSpectrum A)] in
@[simp]
theorem piQuotHom_apply (I : Ideal A) (a : A) (i : MaximalSpectrum A) :
    piQuotHom A I a i = Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime i.asIdeal) a) :=
  rfl

omit [IsNoetherianRing A] [Finite (MaximalSpectrum A)] in
/-- The kernel of `A → ∏_𝔭 A_𝔭 ⧸ I A_𝔭` is exactly `I`: an element that is locally in `I` at every
maximal ideal is in `I`.  (No hypothesis on `I` is needed.) -/
theorem ker_piQuotHom (I : Ideal A) : RingHom.ker (piQuotHom A I) = I := by
  ext a
  rw [RingHom.mem_ker]
  constructor
  · intro ha
    have key : ∀ i : MaximalSpectrum A, ∃ m ∉ i.asIdeal, m * a ∈ I := by
      intro i
      have h0 : Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime i.asIdeal) a) = 0 :=
        congrFun ha i
      rw [Ideal.Quotient.eq_zero_iff_mem] at h0
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff i.asIdeal.primeCompl
        (Localization.AtPrime i.asIdeal) I a).mp h0
    by_contra hnot
    have hT : I.colon ({a} : Set A) ≠ ⊤ := by
      intro htop
      refine hnot ?_
      have h1 : (1 : A) ∈ I.colon ({a} : Set A) := htop ▸ Submodule.mem_top
      simpa using Submodule.mem_colon_singleton.mp h1
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_le_maximal _ hT
    obtain ⟨m, hm, hma⟩ := key ⟨P, hP⟩
    exact hm (hPle (Submodule.mem_colon_singleton.mpr (by simpa using hma)))
  · intro ha
    funext i
    simp only [piQuotHom_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha

/-- **The semilocal decomposition, surjectivity half.**  If `A` is Noetherian with finitely many
maximal ideals and every prime containing `I` is maximal, then `A → ∏_𝔭 A_𝔭 ⧸ I A_𝔭` is
surjective. -/
theorem piQuotHom_surjective (I : Ideal A)
    (hmax : ∀ P : Ideal A, P.IsPrime → I ≤ P → P.IsMaximal) :
    Function.Surjective (piQuotHom A I) := by
  classical
  have : IsArtinianRing (A ⧸ I) := isArtinianRing_quotient I hmax
  obtain ⟨s, hs1, hs2⟩ := exists_separating I hmax
  set K : MaximalSpectrum A → Ideal A := fun i ↦
    (I.map (algebraMap A (Localization.AtPrime i.asIdeal))).comap
      (algebraMap A (Localization.AtPrime i.asIdeal)) with hK
  have hKmem : ∀ (i : MaximalSpectrum A) (b : A), b ∈ K i ↔ ∃ m ∉ i.asIdeal, m * b ∈ I := by
    intro i b
    rw [hK]
    exact IsLocalization.algebraMap_mem_map_algebraMap_iff i.asIdeal.primeCompl
      (Localization.AtPrime i.asIdeal) I b
  have hin : ∀ i l : MaximalSpectrum A, l ≠ i → s l ∈ K i := fun i l hli ↦
    (hKmem i (s l)).mpr ⟨s i, hs1 i, hs2 i l (Ne.symm hli)⟩
  have hcop : Pairwise (Function.onFun IsCoprime K) := by
    intro i j hij
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_le_maximal _ hne
    refine hs1 ⟨P, hP⟩ ?_
    by_cases hli : (⟨P, hP⟩ : MaximalSpectrum A) = i
    · exact (le_sup_right.trans hPle) (hin j ⟨P, hP⟩ (fun hh ↦ hij (hli ▸ hh ▸ rfl)))
    · exact (le_sup_left.trans hPle) (hin i ⟨P, hP⟩ hli)
  have hsurj : ∀ i : MaximalSpectrum A, Function.Surjective
      (fun a : A ↦ Ideal.Quotient.mk (I.map (algebraMap A (Localization.AtPrime i.asIdeal)))
        (algebraMap A (Localization.AtPrime i.asIdeal) a)) := by
    intro i z
    obtain ⟨u, hu⟩ := IsArtinianRing.localization_surjective
      (Algebra.algebraMapSubmonoid (A ⧸ I) i.asIdeal.primeCompl)
      ((Localization.AtPrime i.asIdeal) ⧸
        (I.map (algebraMap A (Localization.AtPrime i.asIdeal)))) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact ⟨a, hu⟩
  intro z
  choose a ha using fun i ↦ hsurj i (z i)
  obtain ⟨q, hq⟩ := Ideal.quotientInfToPiQuotient_surj hcop
    (fun i ↦ Ideal.Quotient.mk (K i) (a i))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨b, funext fun i ↦ ?_⟩
  have hbi : b - a i ∈ K i := by
    have h1 := congrFun hq i
    rw [Ideal.quotientInfToPiQuotient_mk'] at h1
    exact Ideal.Quotient.eq.mp h1
  have h2 : Ideal.Quotient.mk (I.map (algebraMap A (Localization.AtPrime i.asIdeal)))
      (algebraMap A (Localization.AtPrime i.asIdeal) (b - a i)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hbi
  rw [map_sub, map_sub, sub_eq_zero] at h2
  change Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime i.asIdeal) b) = z i
  rw [h2]
  exact ha i

end SemilocalPi

/-! ### The maximal spectrum of a finite algebra over a local ring -/

section FiniteAlgebra

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B]

/-- Every prime of a finite `R`-algebra `B` containing `𝔪 B` is maximal. -/
theorem isMaximal_of_map_maximalIdeal_le {P : Ideal B} (hP : P.IsPrime)
    (hle : (maximalIdeal R).map (algebraMap R B) ≤ P) : P.IsMaximal := by
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have := hP
  have hPm : (P.comap (algebraMap R B)).IsMaximal := by
    have h1 : maximalIdeal R ≤ P.comap (algebraMap R B) := Ideal.map_le_iff_le_comap.1 hle
    have h2 : (P.comap (algebraMap R B)).IsPrime := hP.comap _
    exact (maximalIdeal.isMaximal R).eq_of_le h2.ne_top h1 ▸ maximalIdeal.isMaximal R
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R B)
    (algebraMap_isIntegral_iff.mpr inferInstance) P hPm

/-- Every maximal ideal of a finite `R`-algebra `B` contains `𝔪 B`, i.e. lies over `𝔪`. -/
theorem map_maximalIdeal_le_of_isMaximal {P : Ideal B} (hP : P.IsMaximal) :
    (maximalIdeal R).map (algebraMap R B) ≤ P := by
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have := hP
  have : (P.comap (algebraMap R B)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R B)
      (algebraMap_isIntegral_iff.mpr inferInstance) P
  rw [Ideal.map_le_iff_le_comap]
  exact le_of_eq (IsLocalRing.eq_maximalIdeal this).symm

end FiniteAlgebra

/-- **A finite algebra over a Noetherian local ring is semilocal.**  (Its reduction mod `𝔪` is a
finite-dimensional algebra over the residue field, hence Artinian.) -/
theorem finite_maximalSpectrum (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] : Finite (MaximalSpectrum B) := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have : IsArtinianRing (B ⧸ (maximalIdeal R).map (algebraMap R B)) :=
    SemilocalPi.isArtinianRing_quotient _
      fun P hP hle ↦ isMaximal_of_map_maximalIdeal_le B hP hle
  have hcm : ∀ k : MaximalSpectrum B,
      (k.asIdeal.map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R B)))).comap
        (Ideal.Quotient.mk _) = k.asIdeal := by
    intro k
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left]
    exact map_maximalIdeal_le_of_isMaximal B k.isMaximal
  refine Finite.of_injective
    (β := PrimeSpectrum (B ⧸ (maximalIdeal R).map (algebraMap R B)))
    (fun i ↦ ⟨i.asIdeal.map (Ideal.Quotient.mk _),
      Ideal.map_isPrime_of_surjective (H := i.isMaximal.isPrime) Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact map_maximalIdeal_le_of_isMaximal B i.isMaximal)⟩) ?_
  intro i j hij
  have h1 := congrArg (fun P : PrimeSpectrum (B ⧸ (maximalIdeal R).map (algebraMap R B)) ↦
    P.asIdeal.comap (Ideal.Quotient.mk _)) hij
  simp only [hcm] at h1
  exact MaximalSpectrum.ext h1

/-! ### Stacks 0325 and the general case of Stacks 07N9 -/

section Product

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B]

/-- Abbreviation: the localization of `B` at a maximal ideal. -/
local notation3 "Bloc" i => Localization.AtPrime (MaximalSpectrum.asIdeal i)

omit [IsNoetherianRing R] in
theorem pow_map_maximalIdeal_prime_isMaximal (n : ℕ) (P : Ideal B) (hP : P.IsPrime)
    (hle : ((maximalIdeal R).map (algebraMap R B)) ^ n ≤ P) : P.IsMaximal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top] at hle
    exact absurd (top_le_iff.1 hle) hP.ne_top
  · exact isMaximal_of_map_maximalIdeal_le B hP
      ((hP.pow_le_iff (n := n) (by lia)).1 hle)

/-- At every finite level, `B ⧸ (𝔪B)ⁿ` is the product of the `B_𝔭 ⧸ (𝔪B)ⁿ B_𝔭`. -/
theorem level_bijective [Finite (MaximalSpectrum B)] (n : ℕ) :
    Function.Bijective (AdicCompletionPi.level
      (I := (maximalIdeal R).map (algebraMap R B))
      (K := fun i : MaximalSpectrum B ↦
        ((maximalIdeal R).map (algebraMap R B)).map (algebraMap B (Bloc i)))
      (fun i ↦ algebraMap B (Bloc i)) (fun _ ↦ le_rfl) n) := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  set I : Ideal B := (maximalIdeal R).map (algebraMap R B) with hI
  have hpow : ∀ i : MaximalSpectrum B,
      (((I.map (algebraMap B (Bloc i))) ^ n) • (⊤ : Ideal (Bloc i))) =
        (I ^ n).map (algebraMap B (Bloc i)) := by
    intro i
    rw [pow_smul_top_eq_pow, ← Ideal.map_pow]
  have hdom : ((I ^ n) • (⊤ : Ideal B)) = I ^ n := pow_smul_top_eq_pow I n
  have hker := SemilocalPi.ker_piQuotHom (A := B) (I ^ n)
  have hsurj := SemilocalPi.piQuotHom_surjective (A := B) (I ^ n)
    (pow_map_maximalIdeal_prime_isMaximal B n)
  constructor
  · intro x y hxy
    obtain ⟨bx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨by', rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : bx - by' ∈ I ^ n := by
      rw [← hker, RingHom.mem_ker]
      funext i
      have h1 := congrFun hxy i
      simp only [AdicCompletionPi.level_apply, AdicCompletionMap.level_mk] at h1
      simp only [SemilocalPi.piQuotHom_apply, Pi.zero_apply]
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem, ← hpow i,
        ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact h1
    rw [Ideal.Quotient.eq, hdom]
    exact hmem
  · intro z
    choose c hc using fun i : MaximalSpectrum B ↦ Ideal.Quotient.mk_surjective (z i)
    obtain ⟨b, hb⟩ := hsurj (fun i ↦ Ideal.Quotient.mk _ (c i))
    refine ⟨Ideal.Quotient.mk _ b, funext fun i ↦ ?_⟩
    simp only [AdicCompletionPi.level_apply, AdicCompletionMap.level_mk]
    have h1 := congrFun hb i
    rw [SemilocalPi.piQuotHom_apply, Ideal.Quotient.eq] at h1
    rw [← hc i, Ideal.Quotient.eq, hpow i]
    exact h1

omit [IsNoetherianRing R] in
/-- `𝔪 B_𝔭 ⊆ 𝔭 B_𝔭`. -/
theorem map_le_maximalIdeal_loc (i : MaximalSpectrum B) :
    ((maximalIdeal R).map (algebraMap R B)).map (algebraMap B (Bloc i)) ≤
      maximalIdeal (Bloc i) := by
  have h0 : i.asIdeal.map (algebraMap B (Bloc i)) = maximalIdeal (Bloc i) :=
    Localization.AtPrime.map_eq_maximalIdeal
  exact h0 ▸ Ideal.map_mono (map_maximalIdeal_le_of_isMaximal B i.isMaximal)

/-- `𝔭 B_𝔭 = √(𝔪 B_𝔭)`: after localizing at `𝔭`, the extension of `𝔪` is `𝔭`-primary, so the
`𝔪`-adic and the `𝔭`-adic topologies on `B_𝔭` agree. -/
theorem exists_pow_maximalIdeal_le_map_loc (i : MaximalSpectrum B) :
    ∃ k : ℕ, 1 ≤ k ∧ (maximalIdeal (Bloc i)) ^ k ≤
      ((maximalIdeal R).map (algebraMap R B)).map (algebraMap B (Bloc i)) := by
  have hB : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have hloc : IsNoetherianRing (Bloc i) :=
    IsLocalization.isNoetherianRing i.asIdeal.primeCompl _ hB
  have hrad : maximalIdeal (Bloc i) ≤
      (((maximalIdeal R).map (algebraMap R B)).map (algebraMap B (Bloc i))).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP ↦ ?_
    have hPp : P.IsPrime := hP.2
    have hcp : (P.comap (algebraMap B (Bloc i))).IsPrime := hPp.comap _
    have hcle : (maximalIdeal R).map (algebraMap R B) ≤ P.comap (algebraMap B (Bloc i)) :=
      Ideal.map_le_iff_le_comap.1 hP.1
    have hcmax : (P.comap (algebraMap B (Bloc i))).IsMaximal :=
      isMaximal_of_map_maximalIdeal_le B hcp hcle
    have hsub : P.comap (algebraMap B (Bloc i)) ≤ i.asIdeal := by
      intro b hb
      by_contra hbn
      have hunit : IsUnit (algebraMap B (Bloc i) b) :=
        IsLocalization.map_units (Bloc i) (⟨b, hbn⟩ : i.asIdeal.primeCompl)
      exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem P hb hunit)
    have heq : P.comap (algebraMap B (Bloc i)) = i.asIdeal :=
      hcmax.eq_of_le i.isMaximal.ne_top hsub
    calc maximalIdeal (Bloc i) = i.asIdeal.map (algebraMap B (Bloc i)) :=
          (Localization.AtPrime.map_eq_maximalIdeal).symm
      _ = (P.comap (algebraMap B (Bloc i))).map (algebraMap B (Bloc i)) := by rw [heq]
      _ ≤ P := Ideal.map_comap_le
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact ⟨k + 1, by lia, le_trans (Ideal.pow_le_pow_right (by lia)) hk⟩

/-- **The completion of a finite algebra over a Noetherian local ring is a product of complete
local rings.**  Let `R` be a Noetherian local ring with maximal ideal `𝔪` and let `B` be a finite
`R`-algebra with (finitely many) maximal ideals `𝔭`, all lying over `𝔪`.  Then the `𝔪B`-adic
completion of `B` is the product of the completions of the local rings `B_𝔭` at their maximal
ideals.

This is the substance of the proof of Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9)
(steps 2–4: going-up, the Artinian decomposition of `B ⧸ 𝔪ⁿB`, and passing to the limit), and it
is what gives Stacks [0325](https://stacks.math.columbia.edu/tag/0325) once `R` is complete
(`DartLean.equivPiOfIsAdicComplete`). -/
noncomputable def adicCompletionEquivPi [Finite (MaximalSpectrum B)] :
    AdicCompletion ((maximalIdeal R).map (algebraMap R B)) B ≃+*
      ∀ i : MaximalSpectrum B, AdicCompletion (maximalIdeal (Bloc i)) (Bloc i) :=
  (RingEquiv.ofBijective _ (AdicCompletionPi.bijective_of_level
    (I := (maximalIdeal R).map (algebraMap R B))
    (K := fun i : MaximalSpectrum B ↦
      ((maximalIdeal R).map (algebraMap R B)).map (algebraMap B (Bloc i)))
    (fun i ↦ algebraMap B (Bloc i)) (fun _ ↦ le_rfl)
    (level_bijective B))).trans (RingEquiv.piCongrRight fun i ↦
      AdicCompletionCofinal.equiv (l := 1)
        (k := (exists_pow_maximalIdeal_le_map_loc B i).choose)
        (by simpa using map_le_maximalIdeal_loc B i)
        (exists_pow_maximalIdeal_le_map_loc B i).choose_spec.2
        (by simpa using (exists_pow_maximalIdeal_le_map_loc B i).choose_spec.1))

/-- **The general case of Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9)**
(= Algebra Lemma 10.97.8), as a ring isomorphism.  Let `R` be a Noetherian local ring with maximal
ideal `𝔪` and let `B` be a finite `R`-algebra.  Then `B` has finitely many maximal ideals
`𝔭₁, …, 𝔭_r`, all lying over `𝔪`, and
`R^∧ ⊗[R] B ≃ ∏ᵢ (B_{𝔭ᵢ})^∧`,
each factor completed at its own maximal ideal.

(When `B` is itself local this is `DartLean.tensorEquivLocal`, proved in
`DartLean/Slop/Completion/CompletionQuotient.lean`.) -/
@[stacks 07N9]
noncomputable def tensorRingEquivPi :
    (AdicCompletion (maximalIdeal R) R) ⊗[R] B ≃+*
      ∀ i : MaximalSpectrum B, AdicCompletion (maximalIdeal (Bloc i)) (Bloc i) :=
  have := finite_maximalSpectrum R B
  (AdicCompletionBase.tensorEquiv (maximalIdeal R) B).toRingEquiv.trans
    (adicCompletionEquivPi B)

theorem adicCompletionEquivPi_apply [Finite (MaximalSpectrum B)]
    (x : AdicCompletion ((maximalIdeal R).map (algebraMap R B)) B) (i : MaximalSpectrum B) :
    adicCompletionEquivPi B x i =
      AdicCompletionCofinal.equiv (l := 1)
        (k := (exists_pow_maximalIdeal_le_map_loc B i).choose)
        (by simpa using map_le_maximalIdeal_loc B i)
        (exists_pow_maximalIdeal_le_map_loc B i).choose_spec.2
        (by simpa using (exists_pow_maximalIdeal_le_map_loc B i).choose_spec.1)
        (AdicCompletionMap.ringHom (algebraMap B (Bloc i)) le_rfl x) := rfl

theorem adicCompletionEquivPi_of [Finite (MaximalSpectrum B)] (b : B) (i : MaximalSpectrum B) :
    adicCompletionEquivPi B (AdicCompletion.of ((maximalIdeal R).map (algebraMap R B)) B b) i =
      AdicCompletion.of (maximalIdeal (Bloc i)) (Bloc i) (algebraMap B (Bloc i) b) := by
  rw [adicCompletionEquivPi_apply, AdicCompletionMap.ringHom_of, AdicCompletionCofinal.equiv_of]

theorem tensorRingEquivPi_apply (x : (AdicCompletion (maximalIdeal R) R) ⊗[R] B)
    (i : MaximalSpectrum B) :
    tensorRingEquivPi B x i =
      letI := finite_maximalSpectrum R B
      adicCompletionEquivPi B (AdicCompletionBase.tensorEquiv (maximalIdeal R) B x) i := rfl

@[simp]
theorem tensorRingEquivPi_one_tmul (b : B) (i : MaximalSpectrum B) :
    tensorRingEquivPi B (1 ⊗ₜ[R] b) i =
      AdicCompletion.of (maximalIdeal (Bloc i)) (Bloc i) (algebraMap B (Bloc i) b) := by
  have := finite_maximalSpectrum R B
  rw [tensorRingEquivPi_apply, AdicCompletionBase.tensorEquiv_tmul, map_one, one_mul]
  exact adicCompletionEquivPi_of B b i

/-- **The general case of Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9)** as an
`R`-algebra isomorphism.

Stacks states 07N9 for an arbitrary Noetherian ring `R` and a prime `𝔭 ⊆ R`
(`R_𝔭^∧ ⊗_R S = ∏ᵢ S_{𝔮ᵢ}^∧`, the product over the primes of `S` lying over `𝔭`); that form
follows from this one applied to `R_𝔭` and `S ⊗_R R_𝔭`, whose maximal ideals are exactly the
`𝔮ᵢ`.  The local form stated here is the one 07PP consumes. -/
@[stacks 07N9]
noncomputable def tensorEquivPi :
    (AdicCompletion (maximalIdeal R) R) ⊗[R] B ≃ₐ[R]
      ∀ i : MaximalSpectrum B, AdicCompletion (maximalIdeal (Bloc i)) (Bloc i) :=
  have := finite_maximalSpectrum R B
  AlgEquiv.ofRingEquiv (f := tensorRingEquivPi B) fun r ↦ by
    funext i
    rw [tensorRingEquivPi_apply, AlgEquiv.commutes, AdicCompletion.algebraMap_apply,
      adicCompletionEquivPi_of, Pi.algebraMap_apply, AdicCompletion.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]

/-- **Stacks [0325](https://stacks.math.columbia.edu/tag/0325)** (Algebra Lemma 10.160.2, second
assertion): *given a finite ring map `R → B` with `R` a Noetherian complete local ring, `B` is a
product of Noetherian complete local rings* — explicitly, `B ≃ₐ[R] ∏_𝔭 (B_𝔭)^∧`, the product
running over the finitely many maximal ideals of `B` and each factor being the completion of the
Noetherian local ring `B_𝔭` at its maximal ideal (so each factor is indeed a Noetherian complete
local ring). -/
@[stacks 0325]
noncomputable def equivPiOfIsAdicComplete [IsAdicComplete (maximalIdeal R) R] :
    B ≃ₐ[R] ∀ i : MaximalSpectrum B, AdicCompletion (maximalIdeal (Bloc i)) (Bloc i) :=
  (((Algebra.TensorProduct.lid R B).symm).trans
    (Algebra.TensorProduct.congr (AdicCompletion.ofAlgEquiv (maximalIdeal R))
      (AlgEquiv.refl (A₁ := B)))).trans (tensorEquivPi B)

end Product

end DartLean
