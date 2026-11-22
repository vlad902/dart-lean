/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import MathlibPRs.PR33379.RingTheory.Gorenstein.CohenMacaulay
public import Mathlib.RingTheory.Length

/-!

# Gorenstein iff exists a vanishing Ext

This file contains the new declarations added by mathlib4 PR #36527 on top of PR #33379's
`Mathlib/RingTheory/Gorenstein/CohenMacaulay.lean`.

-/

@[expose] public section

universe v u

variable {R : Type u} [CommRing R]

open CategoryTheory Abelian IsLocalRing Module RingTheory.Sequence

section

variable [IsLocalRing R] [IsNoetherianRing R]

lemma exists_isPrime_no_insert (p : Ideal R) [p.IsPrime] (lt : p < maximalIdeal R) :
    ∃ q, q.IsPrime ∧ p ≤ q ∧ q < maximalIdeal R ∧
      (∀ r, r.IsPrime → q < r → r = maximalIdeal R) := by
  let S : Set (Ideal R) := {q | q.IsPrime ∧ p ≤ q ∧ q < maximalIdeal R}
  rcases set_has_maximal_iff_noetherian.mpr ‹_› S ⟨p, by simpa [S] using ⟨‹_›, lt⟩⟩ with ⟨q, hq⟩
  use q
  refine ⟨hq.1.1, hq.1.2.1, hq.1.2.2, fun r rp qlt ↦ ?_⟩
  by_contra ne
  absurd qlt
  exact hq.2 r ⟨rp, hq.1.2.1.trans qlt.le, lt_of_le_of_ne (le_maximalIdeal_of_isPrime r) ne⟩

lemma residueField_ext_subsingleton_of_no_insert (p : Ideal R) [p.IsPrime] (lt : p < maximalIdeal R)
    (h : ∀ q, q.IsPrime → p < q → q = maximalIdeal R) (k l : ℕ) (eq : l = k + 1)
    (sub : Subsingleton (Ext (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R) l)) :
    Subsingleton (Ext (ModuleCat.of (Localization.AtPrime p) p.ResidueField)
      (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) k) := by
  have : Subsingleton (Ext (ModuleCat.of R (R ⧸ p)) (ModuleCat.of R R) k) := by
    let e (I : Ideal R) : (ModuleCat.of R (Shrink.{u, u} (R ⧸ I))) ≅ ModuleCat.of R (R ⧸ I) :=
      (Shrink.linearEquiv _ _).toModuleIso
    apply (((extFunctor k).mapIso (e p).op).app
        (ModuleCat.of R R)).addCommGroupIsoToAddEquiv.subsingleton_congr.mpr
    apply ext_subsingleton_of_all_gt (ModuleCat.of R R) k p lt.ne
    intro q qgt qp
    rw [h q qp qgt, ← eq]
    exact (((extFunctor l).mapIso (e (maximalIdeal R)).op).app
      (ModuleCat.of R R)).addCommGroupIsoToAddEquiv.subsingleton_congr.mp sub
  let Rp := Localization.AtPrime p
  let f := Submodule.toLocalizedQuotient' Rp p.primeCompl (Algebra.linearMap R Rp) p
  have eqm : Submodule.localized' Rp p.primeCompl (Algebra.linearMap R Rp) p = maximalIdeal Rp := by
    rw [Ideal.localized'_eq_map, Localization.AtPrime.map_eq_maximalIdeal]
  let g : (ModuleCat.of R (R ⧸ p)) →ₗ[R] (ModuleCat.of Rp p.ResidueField) :=
    ((Submodule.quotEquivOfEq _ _ eqm).restrictScalars R).comp f
  have : IsLocalizedModule.AtPrime p g :=
    IsLocalizedModule.of_linearEquiv p.primeCompl f _
  let h : (ModuleCat.of R R) →ₗ[R] (ModuleCat.of Rp Rp) := Algebra.linearMap R Rp
  have isl := Ext.isLocalizedModule p.primeCompl (Localization.AtPrime p) g
    (IsLocalizedModule.of_linearEquiv p.primeCompl f _) h inferInstance k
  exact isl.subsingleton_of_subsingleton

lemma Module.length_ne_top_of_support_subset (M : Type*) [AddCommGroup M] [Module R M]
    [fin : Module.Finite R M] (h : support R M ⊆ {closedPoint R}) : Module.length R M ≠ ⊤ := by
  induction fin using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N => simp
  | quotient N p e =>
    simp only [e.support_eq, support_eq_zeroLocus, Ideal.annihilator_quotient,
      Set.subset_singleton_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at h
    have : IsSimpleModule R (R ⧸ p.asIdeal) := isSimpleModule_iff_isCoatom.mpr (by
      simpa [p.ext_iff.mp (h p (le_refl _)), closedPoint] using (maximalIdeal.isMaximal R).out)
    simp [e.length_eq]
  | exact N₁ N₂ N₃ f g inj surj exac ih1 ih3 =>
    simp only [Module.support_of_exact exac inj surj, Set.union_subset_iff] at h
    rw [Module.length_eq_add_of_exact f g inj surj exac, ← ENat.natCast_toNat_eq_self.mpr (ih1 h.1),
      ← ENat.natCast_toNat_eq_self.mpr (ih3 h.2), ← Nat.cast_add]
    exact ENat.natCast_ne_top _

omit [IsLocalRing R] in
lemma LinearMap.surjective_of_injective_of_length_ne_top (M : Type*) [AddCommGroup M] [Module R M]
    [fin : Module.Finite R M] (ne : Module.length R M ≠ ⊤)
    (f : M →ₗ[R] M) (inj : Function.Injective f) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  by_contra netop
  have : IsFiniteLength R M := length_ne_top_iff.mp ne
  have : IsArtinian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp ‹_›).2
  absurd not_le.mpr (Submodule.length_lt netop)
  exact Module.length_le_of_injective f.rangeRestrict ((injective_rangeRestrict_iff f).mpr inj)

set_option backward.isDefEq.respectTransparency false in
lemma isGorensteinLocalRing_of_exists (k : ℕ) (gt : ringKrullDim R < k)
    (h : Subsingleton (Ext (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R) k)) :
    IsGorensteinLocalRing R := by
  obtain ⟨n, hn⟩ := exist_nat_eq' R
  let e (I : Ideal R) : (ModuleCat.of R (Shrink.{u, u} (R ⧸ I))) ≅
    ModuleCat.of R (R ⧸ I) := (Shrink.linearEquiv _ _).toModuleIso
  induction n using Nat.case_strong_induction_on generalizing R k with
  | zero =>
    have : Ring.KrullDimLE 0 R := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hn
    have injlt : HasInjectiveDimensionLT (ModuleCat.of R R) k := by
      apply ModuleCat.hasInjectiveDimensionLT_of_quotients _ _ (fun I ↦ ?_)
      apply ext_subsingleton_of_support_subset _ _ k (fun p hp ↦ ?_)
      rw [Set.mem_ofPred_eq, Ring.KrullDimLE.eq_maximalIdeal_of_isPrime p.asIdeal]
      exact (((extFunctor k).mapIso (e (maximalIdeal R)).op).app
        (ModuleCat.of R R)).addCommGroupIsoToAddEquiv.subsingleton_congr.mp h
    exact (isGorensteinLocalRing_def R).mpr (ne_top_of_lt (injectiveDimension_lt_iff.mpr injlt))
  | succ n ih =>
    have supp_le (M : ModuleCat.{u} R) [Module.Finite R M] :
      Module.support R (Ext M (ModuleCat.of R R) k) ⊆ {closedPoint R} := by
      intro p hp
      by_contra ne
      have ltm : p.asIdeal < maximalIdeal R := lt_of_le_of_ne (le_maximalIdeal_of_isPrime p.asIdeal) (by
        simpa [PrimeSpectrum.ext_iff, closedPoint] using ne)
      rcases exists_isPrime_no_insert p.asIdeal ltm with ⟨q, qp, ple, qlt, hq⟩
      let Rq := Localization.AtPrime q
      obtain ⟨m, hm⟩ := exist_nat_eq' Rq
      have mle : m ≤ n := by
        rw [← Order.lt_add_one_iff, ← Nat.cast_lt (α := WithBot ℕ∞), ← hm, ← hn,
          IsLocalization.AtPrime.ringKrullDim_eq_height q,
          ← maximalIdeal_height_eq_ringKrullDim, WithBot.coe_lt_coe]
        exact Ideal.height_strict_mono_of_isPrime qlt
      simp only [hn, Nat.cast_lt] at gt
      have mlt : m < k - 1 := by omega
      have isg : IsGorensteinLocalRing Rq := by
        apply ih m mle (k - 1) (lt_of_eq_of_lt hm (Nat.cast_lt.mpr mlt)) _ hm
        exact residueField_ext_subsingleton_of_no_insert q qlt hq (k - 1) k (by omega) h
      have injlt : HasInjectiveDimensionLT (ModuleCat.of Rq Rq) k := by
        rw [← injectiveDimension_lt_iff,
          injectiveDimension_eq_ringKrullDim_of_isGorensteinLocalRing, hm, Nat.cast_lt]
        omega
      have qmem : ⟨q, qp⟩ ∈ support R (Ext M (ModuleCat.of R R) k) :=
        Module.mem_support_iff_of_finite.mpr ((Module.mem_support_iff_of_finite.mp hp).trans ple)
      let Mq := ModuleCat.of Rq (LocalizedModule.AtPrime q M)
      let g : M →ₗ[R] Mq := LocalizedModule.mkLinearMap q.primeCompl M
      let h : (ModuleCat.of R R) →ₗ[R] (ModuleCat.of Rq Rq) := Algebra.linearMap R Rq
      have isl := Ext.isLocalizedModule q.primeCompl Rq g inferInstance h inferInstance k
      have : Subsingleton (Ext Mq (ModuleCat.of Rq Rq) k) := injlt.subsingleton _ k k (le_refl _) Mq
      absurd qmem
      simp only [notMem_support_iff]
      exact (@IsLocalizedModule.linearEquiv R _ q.primeCompl _ _ _ _ _ _ _ _ _
        (LocalizedModule.mkLinearMap q.primeCompl _) _ _ isl).subsingleton
    let S := {p : Ideal R | p.IsPrime ∧
      Nontrivial (Ext (ModuleCat.of R (R ⧸ p)) (ModuleCat.of R R) k)}
    have empty (nept : S.Nonempty) : False := by
      rcases set_has_maximal_iff_noetherian.mpr ‹_› S nept with ⟨p, ⟨_, ntr⟩, hp⟩
      have pne : p ≠ maximalIdeal R := by
        by_contra eq
        rw [eq, ← not_subsingleton_iff_nontrivial] at ntr
        exact ntr h
      have plt : p < maximalIdeal R :=  lt_of_le_of_ne (le_maximalIdeal_of_isPrime p) pne
      obtain ⟨x, hx, nmem⟩ : ∃ x ∈ maximalIdeal R, x ∉ p := Set.exists_of_ssubset plt
      have reg : IsSMulRegular (R ⧸ p) x := by
        refine isSMulRegular_iff_right_eq_zero_of_smul.mpr (fun r hr ↦ ?_)
        simpa [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem, nmem] using hr
      have : Subsingleton (Ext (ModuleCat.of R (QuotSMulTop x (R ⧸ p))) (ModuleCat.of R R) k) := by
        apply ext_subsingleton_of_support_subset
        intro q hq
        have qnin : q.asIdeal ∉ S := by
          apply (hp q.asIdeal).mt
          simp only [support_quotSMulTop, Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
            Set.singleton_subset_iff, SetLike.mem_coe, Module.mem_support_iff_of_finite] at hq
          apply not_not.mpr (lt_of_le_of_ne _ (ne_of_mem_of_not_mem' hq.2 nmem).symm)
          exact le_of_eq_of_le Ideal.annihilator_quotient.symm hq.1
        simp only [Set.mem_ofPred_eq, q.isPrime, true_and, not_nontrivial_iff_subsingleton, S] at qnin
        exact (((extFunctor k).mapIso (e q.asIdeal).op).app
          (ModuleCat.of R R)).addCommGroupIsoToAddEquiv.subsingleton_congr.mp qnin
      let S := (ModuleCat.of R (R ⧸ p)).smulShortComplex x
      have S_exact : S.ShortExact := IsSMulRegular.smulShortComplex_shortExact reg
      have exac := Ext.contravariant_sequence_exact₂' S_exact (ModuleCat.of R R) k
      have mono := exac.mono_g ((@AddCommGrpCat.isZero_of_subsingleton _ this).eq_zero_of_src _)
      have : S.f = x • 𝟙 (ModuleCat.of R (R ⧸ p)) := rfl
      simp only [S, this, AddCommGrpCat.mono_iff_injective, AddCommGrpCat.hom_ofHom] at mono
      simp only [ModuleCat.smulShortComplex] at mono
      have surjx : Function.Surjective
        (x • LinearMap.id (R := R) (M := Ext (ModuleCat.of R (R ⧸ p)) (ModuleCat.of R R) k)) := by
        apply LinearMap.surjective_of_injective_of_length_ne_top _
          (Module.length_ne_top_of_support_subset _ (supp_le _))
        convert mono
        ext y
        simp [Ext.mk₀_smul]
      have : x ∈ (Module.annihilator R (Ext (ModuleCat.of R (R ⧸ p))
        (ModuleCat.of R R) k)).jacobson := maximalIdeal_le_jacobson _ hx
      absurd Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator this
      rw [eq_comm, eq_top_iff]
      intro y hy
      rcases surjx y with ⟨z, hz⟩
      simpa [← hz] using Submodule.smul_mem_pointwise_smul z x _ hy
    have ext_zero (p : Ideal R) [p.IsPrime] :
      Subsingleton (Ext (ModuleCat.of R (R ⧸ p)) (ModuleCat.of R R) k) := by
      by_contra! ntr
      exact empty ⟨p, ⟨‹_›, ntr⟩⟩
    have injlt : HasInjectiveDimensionLT (ModuleCat.of R R) k := by
      apply ModuleCat.hasInjectiveDimensionLT_of_quotients _ _ (fun I ↦ ?_)
      apply ext_subsingleton_of_support_subset _ _ k (fun p hp ↦ ?_)
      apply (((extFunctor k).mapIso (e p.asIdeal).op).app
        (ModuleCat.of R R)).addCommGroupIsoToAddEquiv.subsingleton_congr.mp (ext_zero p.asIdeal)
    exact (isGorensteinLocalRing_def R).mpr (injectiveDimension_lt_iff.mpr injlt).ne_top

end
