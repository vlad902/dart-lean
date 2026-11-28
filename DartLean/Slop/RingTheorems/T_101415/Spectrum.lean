module

public import DartLean.Slop.RingTheorems.T_101157
public import DartLean.Slop.Excellence.J2LocalDomainHelpers
public import DartLean.Slop.Modules.CoherentRules
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

/-! # Minimal primes and radicals in J-2 rings -/

namespace DartLean.J2Krull

universe u

variable {R : Type u} [CommRing R]

private theorem annihilator_of_minimalPrime [IsReduced R] (hJ : IsJ2 R)
    (P : Ideal R) (hP : P ∈ minimalPrimes R) :
    ∃ t ∉ P, ∀ x, x * t = 0 ↔ x ∈ P := by
  let : P.IsPrime := hP.1.1
  let : WellFoundedGT (LeftAnnihilatorPoset R) := J2Goldie.wellFoundedGT hJ
  obtain ⟨t, ht, ht'⟩ := CoherentRules.exists_ann_eq_ker (R := R) inferInstance P
  refine ⟨t, ht, fun x => (ht' x).trans ?_⟩
  let A := Localization.AtPrime P
  let f := algebraMap R A
  have hmin : IsLocalRing.maximalIdeal A ∈ minimalPrimes A := by
    change _ ∈ (⊥ : Ideal A).minimalPrimes
    rw [← Ideal.map_bot (f := f), IsLocalization.minimalPrimes_map P.primeCompl A,
      Set.mem_preimage, Localization.AtPrime.under_maximalIdeal]
    exact hP
  have hbot : IsLocalRing.maximalIdeal A = ⊥ := by
    have hmin' : IsLocalRing.maximalIdeal A ≤ nilradical A := by
      rw [nilradical_eq_sInf]
      apply le_sInf
      intro Q hQ
      have hM := hmin.2 ⟨hQ, bot_le⟩ (IsLocalRing.le_maximalIdeal hQ.ne_top)
      exact hM
    exact le_bot_iff.mp (hmin'.trans (by rw [nilradical_eq_zero]; exact le_rfl))
  rw [RingHom.mem_ker, ← Ideal.mem_bot, ← hbot]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff A P x

private theorem finite_minimalPrimes_of_reduced [IsReduced R] (hJ : IsJ2 R) :
    (minimalPrimes R).Finite := by
  classical
  by_contra h
  let e : ℕ ↪ minimalPrimes R := Set.Infinite.natEmbedding _ h
  choose t ht hmul using fun n => annihilator_of_minimalPrime hJ (e n).val (e n).property
  refine J2Goldie.no_orthogonal hJ t (fun n h0 => ht n (h0 ▸ Ideal.zero_mem _)) ?_
  intro i j hij
  have hne : (e i : Ideal R) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
  have hnot : ¬ (e i : Ideal R) ≤ e j := fun h =>
    hne (le_antisymm h ((e j).property.2 (e i).property.1 h))
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hnot
  have hp : (e j : Ideal R).IsPrime := (e j).property.1.1
  have hmem : x * t i ∈ (e j : Ideal R) := by
    rw [(hmul i x).mpr hx]
    exact Ideal.zero_mem _
  exact (hmul j (t i)).mpr ((hp.mem_or_mem hmem).resolve_left hx')

/-- Every ideal of a J-2 ring has finitely many minimal primes. -/
theorem finite_minimalPrimes (hJ : IsJ2 R) (I : Ideal R) : I.minimalPrimes.Finite := by
  let f := Ideal.Quotient.mk I.radical
  have hker : RingHom.ker f = I.radical := Ideal.mk_ker
  have : IsReduced (R ⧸ I.radical) := by
    refine ⟨fun q ⟨n, hn⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical _ ⟨n, hn⟩)
  have hfin := finite_minimalPrimes_of_reduced
    (hJ.of_finiteType (A := R ⧸ I.radical) inferInstance)
  have hmap : I.radical.map f = ⊥ := (congrArg (Ideal.map f) hker.symm).trans (RingHom.map_ker f)
  change (⊥ : Ideal (R ⧸ I.radical)).minimalPrimes.Finite at hfin
  rw [← hmap] at hfin
  rw [Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective, hker, sup_idem] at hfin
  have hinj : Set.InjOn (Ideal.map f) I.radical.minimalPrimes := by
    intro P hP Q hQ h
    have hp : (P.map f).comap f = P := by
      rw [Ideal.comap_map_of_surjective' f Ideal.Quotient.mk_surjective, hker,
        sup_eq_left.mpr hP.1.2]
    have hq : (Q.map f).comap f = Q := by
      rw [Ideal.comap_map_of_surjective' f Ideal.Quotient.mk_surjective, hker,
        sup_eq_left.mpr hQ.1.2]
    exact hp.symm.trans ((congrArg (Ideal.comap f) h).trans hq)
  have hfin' := Set.Finite.of_finite_image hfin hinj
  simpa only [Ideal.radical_minimalPrimes] using hfin'

/-- A J-2 ring has ACC on prime ideals. -/
theorem wf_primes (hJ : IsJ2 R) : WellFoundedGT {P : Ideal R // P.IsPrime} := by
  rw [WellFoundedGT, wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨q, hq⟩ => J2LocalDomain.not_strictMono_of_isJ2 hJ
    (fun n => (q n).val) (fun n => (q n).property) (strictMono_nat_of_lt_succ hq)⟩

/-- Each ideal of a J-2 ring has the same radical as a finitely generated subideal. -/
theorem exists_fg_le_radical (hJ : IsJ2 R) (I : Ideal R) :
    ∃ F : Ideal R, F.FG ∧ F ≤ I ∧ I ≤ F.radical := by
  classical
  let := wf_primes hJ
  have aux (Q : {P : Ideal R // P.IsPrime}) :
      ∃ F : Ideal R, F.FG ∧ F ≤ I ∧
        ∀ (Z : Ideal R), Z.IsPrime → Q.val ≤ Z → F ≤ Z → I ≤ Z := by
    induction Q using WellFoundedGT.induction with
    | ind Q ih =>
      by_cases hQI : I ≤ Q.val
      · exact ⟨⊥, Submodule.fg_bot, bot_le, fun _ _ hQZ _ => hQI.trans hQZ⟩
      obtain ⟨x, hx, hxQ⟩ := Set.not_subset.mp hQI
      let J := Q.val ⊔ Ideal.span {x}
      let S := (finite_minimalPrimes hJ J).toFinset
      have hle (P : Ideal R) (hP : P ∈ S) : Q.val < P := by
        have hP' : P ∈ J.minimalPrimes := (Set.Finite.mem_toFinset _).mp hP
        refine lt_of_le_of_ne (le_sup_left.trans hP'.1.2) fun heq => hxQ ?_
        exact heq ▸ hP'.1.2 ((le_sup_right : Ideal.span {x} ≤ J) (Ideal.subset_span rfl))
      have ex (P : Ideal R) (hP : P ∈ S) : ∃ F : Ideal R, F.FG ∧ F ≤ I ∧
          ∀ Z : Ideal R, Z.IsPrime → P ≤ Z → F ≤ Z → I ≤ Z :=
        ih ⟨P, ((Set.Finite.mem_toFinset _).mp hP).1.1⟩ (hle P hP)
      choose! F hfg hFI hF using ex
      refine ⟨Ideal.span {x} ⊔ S.sup F,
        (Submodule.fg_span_singleton _).sup (Submodule.fg_finset_sup _ _ hfg),
        sup_le ((Ideal.span_singleton_le_iff_mem I).mpr hx) (Finset.sup_le hFI), ?_⟩
      intro Z hZ hQZ hGZ
      have hJZ : J ≤ Z := sup_le hQZ (le_sup_left.trans hGZ)
      obtain ⟨P, hP, hPZ⟩ := Ideal.exists_minimalPrimes_le hJZ
      have hPS : P ∈ S := (Set.Finite.mem_toFinset _).mpr hP
      exact hF P hPS Z hZ hPZ ((Finset.le_sup hPS).trans (le_sup_right.trans hGZ))
  -- one `F` for each of the finitely many minimal primes of `R`
  let M := (finite_minimalPrimes hJ ⊥).toFinset
  have ex (Q : Ideal R) (hQ : Q ∈ M) : ∃ F : Ideal R, F.FG ∧ F ≤ I ∧
      ∀ Z : Ideal R, Z.IsPrime → Q ≤ Z → F ≤ Z → I ≤ Z :=
    aux ⟨Q, ((Set.Finite.mem_toFinset _).mp hQ).1.1⟩
  choose! F hfg hFI hF using ex
  refine ⟨M.sup F, Submodule.fg_finset_sup _ _ hfg, Finset.sup_le hFI, ?_⟩
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun Z ⟨hFZ, hZ⟩ => ?_
  obtain ⟨Q, hQ, hQZ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Z)
  have hQM : Q ∈ M := (Set.Finite.mem_toFinset _).mpr hQ
  exact hF Q hQM Z hZ hQZ ((Finset.le_sup hQM).trans hFZ)

end DartLean.J2Krull
