/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import Mathlib.LinearAlgebra.LeftExact

public import MathlibPRs.PR36527.RingTheory.Gorenstein.CohenMacaulay
public import MathlibPRs.PR26245.RingTheory.CohenMacaulay.Catenary
public import Mathlib.RingTheory.Length

/-!

# Gorenstein local ring is Cohen--Macaulay local ring of type one

This file contains the new declarations added by mathlib4 PR #33380 on top of PR #33379 /
PR #36527's `Mathlib/RingTheory/Gorenstein/CohenMacaulay.lean`.

-/

@[expose] public section

universe v u

variable {R : Type u} [CommRing R]

open CategoryTheory Abelian IsLocalRing Module RingTheory.Sequence

section

--`Ext` iso quotient regular sequence

variable [Small.{v} R]

lemma postcomp_extClass_surjective (M N : ModuleCat.{v} R) (x : R) (reg : IsSMulRegular M x)
    (mem : x ∈ Module.annihilator R N) {a b : ℕ} (h : a + 1 = b) :
    Function.Surjective (reg.smulShortComplex_shortExact.extClass.postcomp N h) := by
  have epi := (Ext.covariant_sequence_exact₁' N reg.smulShortComplex_shortExact a b h).epi_f
    (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator mem b)
  exact (AddCommGrpCat.epi_iff_surjective _).mp epi

lemma ext_subsingleton_of_regualr_sequence (M N : ModuleCat.{v} R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (mem : ∀ r ∈ rs, r ∈ Module.annihilator R N)
    (n : ℕ) (hn : n < rs.length) : Subsingleton (Ext N M n) := by
  induction n generalizing M rs with
  | zero =>
    match rs with
    | [] => simp at hn
    | a :: rs' =>
      simp only [List.mem_cons, forall_eq_or_imp] at mem
      rw [Ext.homEquiv₀.subsingleton_congr, ModuleCat.homEquiv.subsingleton_congr]
      exact IsSMulRegular.linearMap_subsingleton_of_mem_annihilator
        ((isWeaklyRegular_cons_iff _ _ _).mp reg).1 mem.1
  | succ n ih =>
    match rs with
    | [] => simp at hn
    | a :: rs' =>
      simp only [List.length_cons, add_lt_add_iff_right] at hn
      have reg' := (isWeaklyRegular_cons_iff _ _ _).mp reg
      have mem' := mem
      simp only [List.mem_cons, forall_eq_or_imp] at mem'
      have : Subsingleton (Ext N (M.smulShortComplex a).X₃ n) :=
        ih (ModuleCat.of R (QuotSMulTop a M)) reg'.2 mem'.2 hn
      exact (postcomp_extClass_surjective M N a reg'.1 mem'.1 (rfl : n + 1 = n + 1)).subsingleton

lemma postcomp_extClass_bijective_of_lt (M N : ModuleCat.{v} R) (x : R) (reg : IsSMulRegular M x)
    (mem : x ∈ Module.annihilator R N) {a b : ℕ} (h : a + 1 = b)
    {rs : List R} (reg' : IsWeaklyRegular M rs) (mem' : ∀ r ∈ rs, r ∈ Module.annihilator R N)
    (ltlen : a < rs.length) :
    Function.Bijective (reg.smulShortComplex_shortExact.extClass.postcomp N h) := by
  refine ⟨?_, postcomp_extClass_surjective M N x reg mem h⟩
  have : Subsingleton (Ext N (M.smulShortComplex x).X₂ a) :=
    ext_subsingleton_of_regualr_sequence M N reg' mem' a ltlen
  have mono := (Ext.covariant_sequence_exact₃' N reg.smulShortComplex_shortExact a b h).mono_g
    (Limits.IsZero.eq_zero_of_src (AddCommGrpCat.isZero_of_subsingleton _) _)
  exact (AddCommGrpCat.mono_iff_injective _).mp mono

/-- For `(r1, ... rk)` an `M`-regular contained in `Ann(N)`, the linear map from
`N →ₗ[R] M⧸(r1, ... rk)` to `Ext N M k` defined by compostion of connection maps in
long exact sequence of `Ext`. -/
noncomputable def QuotientRegularSequenceToExt (M N : ModuleCat.{v} R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (mem : ∀ r ∈ rs, r ∈ Module.annihilator R N) :
    (N →ₗ[R] M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) →ₗ[R] Ext N M rs.length :=
  match rs with
  | [] => List.length_nil ▸
    ((Submodule.quotEquivOfEqBot (Ideal.ofList [] • ⊤ : Submodule R M) (by simp)).congrRight.trans
      (ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm)).toLinearMap
  | a :: rs' =>
    (((isWeaklyRegular_cons_iff _ a rs').mp
      reg).1.smulShortComplex_shortExact.extClass.postcompOfLinear R N
      (rs'.length_cons.symm)).comp
      ((QuotientRegularSequenceToExt (ModuleCat.of R (QuotSMulTop a M)) N
      ((isWeaklyRegular_cons_iff _ a rs').mp reg).2
      (fun r hr ↦ mem r (List.mem_cons_of_mem a hr))).comp
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M a rs').congrRight.toLinearMap)

set_option backward.isDefEq.respectTransparency false in
lemma quotientRegularSequenceToExt_bijective (M N : ModuleCat.{v} R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (mem : ∀ r ∈ rs, r ∈ Module.annihilator R N) :
    Function.Bijective (QuotientRegularSequenceToExt M N reg mem) := by
  match rs with
  | [] =>
    exact LinearEquiv.bijective _
  | a :: rs' =>
    simp only [List.length_cons, QuotientRegularSequenceToExt, ModuleCat.smulShortComplex,
      LinearMap.coe_comp]
    have reg' := (isWeaklyRegular_cons_iff _ _ _).mp reg
    have mem' := mem
    simp only [List.mem_cons, forall_eq_or_imp] at mem'
    apply Function.Bijective.comp _
    · apply Function.Bijective.comp _ (LinearEquiv.bijective _)
      exact quotientRegularSequenceToExt_bijective
        (ModuleCat.of R (QuotSMulTop a M)) N reg'.2 mem'.2
    · exact postcomp_extClass_bijective_of_lt M N a reg'.1 mem'.1
        (rs'.length_cons (a := a)).symm reg mem (by simp)

/-- The linear equivalence obtained from the bijectivity of `QuotientRegularSequenceToExt`. -/
noncomputable def ExtEquivQuotientRegularSequence (M N : ModuleCat.{v} R) {rs : List R}
    (reg : IsWeaklyRegular M rs) (mem : ∀ r ∈ rs, r ∈ Module.annihilator R N) :
    Ext N M rs.length ≃ₗ[R] (N →ₗ[R] M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) :=
  (LinearEquiv.ofBijective (QuotientRegularSequenceToExt M N reg mem)
    (quotientRegularSequenceToExt_bijective M N reg mem)).symm

end

section

/-- An ideal `I` is irreducible if intersection of two ideals equals `I`
implies one of them exactly being `I`. -/
class Ideal.isIrreducible (I : Ideal R) : Prop where
  irr : ∀ {J₁ J₂ : Ideal R}, J₁ ⊓ J₂ = I → (J₁ = I ∨ J₂ = I)

lemma Ideal.irreducible_iff_bot_irreducible (J : Ideal R) :
    J.isIrreducible ↔ (⊥ : Ideal (R ⧸ J)).isIrreducible := by
  refine ⟨fun h ↦ ⟨fun {I₁ I₂} eq ↦ ?_⟩, fun h ↦ ⟨fun {I₁ I₂} eq ↦ ?_⟩⟩
  · have : I₁.comap (Ideal.Quotient.mk J) ⊓ I₂.comap (Ideal.Quotient.mk J) = J := by
      rw [← Ideal.comap_inf, eq, ← RingHom.ker_eq_comap_bot, mk_ker]
    rcases h.irr this with eq1|eq2
    · left
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective I₁,
        eq1, map_quotient_self]
    · right
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective I₂,
        eq2, map_quotient_self]
  · have : I₁.map (Ideal.Quotient.mk J) ⊓ I₂.map (Ideal.Quotient.mk J) = ⊥ := by
      apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      rw [Ideal.comap_inf, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        mk_ker]
      simp [← eq]
    rcases h.irr this with eq'|eq'
    <;> simp only [map_eq_bot_iff_le_ker, mk_ker] at eq'
    <;> simp [le_antisymm eq' (by simp [← eq])]

variable [IsLocalRing R]

variable (R) in
lemma quotient_maximal_hom_nontrivial [IsArtinianRing R] :
    Nontrivial (R ⧸ maximalIdeal R →ₗ[R] R) := by
  have : maximalIdeal R ∈ associatedPrimes R R := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rw [annihilator_eq_bot.mpr inferInstance]
    exact (maximalIdeal R).mem_minimalPrimes_of_krullDimLE_zero
  rcases (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp this with ⟨_, f, hf⟩
  exact nontrivial_of_ne f 0 (LinearMap.ne_zero_of_injective hf)

lemma exist_linearMap_range_le_of_ne_bot [IsArtinianRing R] {I : Ideal R} (ne : I ≠ ⊥) :
    ∃ (f : (R ⧸ maximalIdeal R →ₗ[R] R)), Function.Injective f ∧ LinearMap.range f ≤ I := by
  have : maximalIdeal R ∈ associatedPrimes R I := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    apply Ring.KrullDimLE.mem_minimalPrimes_iff_le_of_isPrime.mpr (IsLocalRing.le_maximalIdeal ?_)
    simp [Module.annihilator_eq_top_iff, Submodule.subsingleton_iff_eq_bot, ne]
  rcases (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp this with ⟨_, f, hf⟩
  use I.subtype.comp f
  simpa [hf] using (le_of_le_of_eq (LinearMap.range_comp_le_range _ _) I.range_subtype)

lemma Ideal.bot_isIrreducible_iff_isPrincipal [IsArtinianRing R] :
    (⊥ : Ideal R).isIrreducible ↔ (⊤ : Submodule R (R ⧸ maximalIdeal R →ₗ[R] R)).IsPrincipal := by
  have := quotient_maximal_hom_nontrivial R
  let : Field (R ⧸ maximalIdeal R) := Quotient.field (maximalIdeal R)
  refine ⟨fun irr ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨fun {I₁ I₂} infI ↦ ?_⟩⟩
  · obtain ⟨f, fne0⟩ : ∃ (f : (R ⧸ maximalIdeal R →ₗ[R] R)), f ≠ 0 := exists_ne 0
    use f
    apply le_antisymm _ le_top
    intro g _
    rw [Submodule.mem_span_singleton]
    by_cases geq0 : g = 0
    · use 0
      simp [geq0]
    · obtain ⟨x, hx, xne0⟩ : ∃ x ∈ LinearMap.range f ⊓ LinearMap.range g, x ≠ 0 := by
        apply Submodule.exists_mem_ne_zero_of_ne_bot (irr.irr.mt ?_)
        simp [LinearMap.range_eq_bot, fne0, geq0]
      rcases Submodule.mem_inf.mp hx with ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
      have zne0 : z ≠ 0 := by
        by_contra eq0
        absurd xne0
        simp [← hz, eq0]
      rcases Ideal.Quotient.mk_surjective y  with ⟨y', hy'⟩
      rcases Ideal.Quotient.mk_surjective z⁻¹ with ⟨z', hz'⟩
      use z' * y'
      ext
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Quotient.mk_eq_mk,
        map_one, LinearMap.smul_apply, ← smul_smul]
      rw [← map_smul, Algebra.smul_def y', Ideal.Quotient.algebraMap_eq, hy', mul_one, hy, ← hz,
        ← map_smul, Algebra.smul_def z', Ideal.Quotient.algebraMap_eq, hz', inv_mul_cancel₀ zne0]
  · by_contra! nebot
    rcases exist_linearMap_range_le_of_ne_bot nebot.1 with ⟨f₁, inj1, hf₁⟩
    rcases exist_linearMap_range_le_of_ne_bot nebot.2 with ⟨f₂, inj2, hf₂⟩
    have mem1 : f₁ ∈ Submodule.span R {f} := by simp [← hf]
    have mem2 : f₂ ∈ Submodule.span R {f} := by simp [← hf]
    rcases Submodule.mem_span_singleton.mp mem1 with ⟨a₁, ha₁⟩
    have ne01 : (Quotient.mk (maximalIdeal R)) a₁ ≠ 0 := by
      by_contra eq0
      absurd LinearMap.ne_zero_of_injective inj1
      apply LinearMap.ext (fun z ↦ ?_)
      rw [← ha₁, LinearMap.smul_apply, ← map_smul, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, eq0, zero_mul, map_zero, LinearMap.zero_apply]
    rcases Submodule.mem_span_singleton.mp mem2 with ⟨a₂, ha₂⟩
    have ne02 : (Quotient.mk (maximalIdeal R)) a₂ ≠ 0 := by
      by_contra eq0
      absurd LinearMap.ne_zero_of_injective inj2
      apply LinearMap.ext (fun z ↦ ?_)
      rw [← ha₂, LinearMap.smul_apply, ← map_smul, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, eq0, zero_mul, map_zero, LinearMap.zero_apply]
    have le1 : LinearMap.range f ≤ I₁ := by
      apply le_trans (fun x hx ↦ ?_) hf₁
      rcases hx with ⟨y, hy⟩
      have : x = f₁ ((Ideal.Quotient.mk (maximalIdeal R) a₁)⁻¹ * y) := by
        rw [← ha₁, LinearMap.smul_apply, ← map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
        simp [ne01, hy]
      simp [this]
    have le2 : LinearMap.range f ≤ I₂ := by
      apply le_trans (fun x hx ↦ ?_) hf₂
      rcases hx with ⟨y, hy⟩
      have : x = f₂ ((Ideal.Quotient.mk (maximalIdeal R) a₂)⁻¹ * y) := by
        rw [← ha₂, LinearMap.smul_apply, ← map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
        simp [ne02, hy]
      simp [this]
    have := le_of_le_of_eq (le_inf le1 le2) infI
    simp only [le_bot_iff, LinearMap.range_eq_bot] at this
    absurd hf
    simp [this]

end

lemma generators_toList_isRegular_of_spanFinrank_eq [IsNoetherianRing R]
    [IsCohenMacaulayLocalRing R] (J : Ideal R) (h : maximalIdeal R ∈ J.minimalPrimes)
    (rank : J.spanFinrank = ringKrullDim R) :
    ∃ (rs : List R), rs.length = ringKrullDim R ∧ Ideal.ofList rs = J ∧ IsRegular R rs := by
  have fg : J.FG := (isNoetherianRing_iff_ideal_fg R).mp ‹_› J
  let : Fintype J.generators := (Submodule.FG.finite_generators fg).fintype
  use J.generators.toFinset.toList
  have len : J.generators.toFinset.toList.length = ringKrullDim R := by
    simp [Finset.length_toList, ← rank, ← Submodule.FG.generators_ncard fg]
  have gen : Ideal.ofList J.generators.toFinset.toList = J := by
    simpa [Ideal.ofList] using Submodule.span_generators J
  rw [← gen] at h
  exact ⟨len, gen, isRegular_of_maximalIdeal_mem_ofList_minimalPrimes _ h len⟩

lemma ext_isPrincipal_iff [IsLocalRing R] (rs : List R) (reg : IsRegular R rs)
    (mem : ∀ x ∈ rs, x ∈ maximalIdeal R) :
    (⊤ : Submodule R (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R)
      rs.length)).IsPrincipal ↔
    (⊤ : Submodule R ((R ⧸ maximalIdeal R) →ₗ[R] R ⧸ Ideal.ofList rs)).IsPrincipal := by
  let e' := (ExtEquivQuotientRegularSequence (ModuleCat.of R R)
    (ModuleCat.of R (R ⧸ maximalIdeal R)) reg.toIsWeaklyRegular (by simpa [Ideal.annihilator_quotient] using mem))
  let e := e'.trans
    (Submodule.quotEquivOfEq _ (Ideal.ofList rs) (by rw [smul_eq_mul, Ideal.mul_top])).congrRight
  exact ⟨fun h ↦ @Submodule.IsPrincipal.of_comap _ _ _ _ _ _ _ _ e.toLinearMap e.surjective ⊤
    (by simpa using h), fun h ↦ @Submodule.IsPrincipal.of_comap _ _ _ _ _ _ _ _
    e.symm.toLinearMap e.symm.surjective ⊤ (by simpa using h)⟩

variable [IsLocalRing R]

lemma hom_isPrincipal_of_injectiveDimension_eq_ringKrullDim_eq_zero [IsNoetherianRing R]
    (h1 : injectiveDimension (ModuleCat.of R R) = 0) (h2 : ringKrullDim R = 0) :
    (⊤ : Submodule R ((R ⧸ maximalIdeal R) →ₗ[R] R)).IsPrincipal := by
  have inj : Module.Injective R R := by
    rw [Module.injective_iff_injective_object, injective_iff_hasInjectiveDimensionLT_one]
    exact (injectiveDimension_le_iff _ 0).mp (le_of_eq h1)
  have maxass : maximalIdeal R ∈ associatedPrimes R R := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rw [annihilator_eq_bot.mpr inferInstance]
    have : Ring.KrullDimLE 0 R := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr h2
    exact Ideal.mem_minimalPrimes_of_krullDimLE_zero (maximalIdeal R)
  rcases (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp maxass with ⟨_, f, hf⟩
  use f
  apply ((Submodule.span_singleton_eq_top_iff _ _).mpr fun g ↦ ?_).symm
  rcases inj.out f hf g with ⟨h, hh⟩
  use h 1
  ext
  simp [hh]

set_option backward.isDefEq.respectTransparency false in
lemma linearMap_isPrincipal_iff (J : Ideal R) (hJ : J ≠ ⊤) :
    letI : IsLocalRing (R ⧸ J) :=
      have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (⊤ : Submodule R (R ⧸ maximalIdeal R →ₗ[R] R ⧸ J)).IsPrincipal ↔
    (⊤ : Submodule (R ⧸ J) ((R ⧸ J) ⧸ maximalIdeal (R ⧸ J) →ₗ[R ⧸ J] R ⧸ J)).IsPrincipal := by
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let e : (R ⧸ maximalIdeal R) ≃ₗ[R] (R ⧸ J) ⧸ maximalIdeal (R ⧸ J) :=
    LinearEquiv.ofBijective
    { __ := ResidueField.map (Ideal.Quotient.mk J)
      map_smul' r x := by
        simp [Algebra.smul_def, IsLocalRing.ResidueField.map_residue,
          IsScalarTower.algebraMap_eq R (R ⧸ J) (ResidueField (R ⧸ J))] }
    (ResidueField.map_bijective_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective)
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · use (f.comp e.symm.toLinearMap).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    apply ((Submodule.span_singleton_eq_top_iff _ _).mpr fun g ↦ ?_).symm
    have : (g.restrictScalars R).comp e.toLinearMap ∈ Submodule.span R {f} := by simp [← hf]
    rcases Submodule.mem_span_singleton.mp this with ⟨r, hr⟩
    use Ideal.Quotient.mk J r
    apply LinearMap.ext (fun x ↦ ?_)
    change (r • f) (e.symm x) = _
    simp [hr]
  · use (f.restrictScalars R).comp e.toLinearMap
    apply ((Submodule.span_singleton_eq_top_iff _ _).mpr fun g ↦ ?_).symm
    have : (g.comp e.symm.toLinearMap).extendScalarsOfSurjective (S := R ⧸ J)
      Ideal.Quotient.mk_surjective ∈ Submodule.span (R ⧸ J) {f} := by simp [← hf]
    rcases Submodule.mem_span_singleton.mp this with ⟨r, hr⟩
    rcases Ideal.Quotient.mk_surjective r with ⟨r', hr'⟩
    use r'
    apply LinearMap.ext (fun x ↦ ?_)
    change ((Ideal.Quotient.mk J) r' • f) (e x) = _
    simp [hr', hr]

lemma ext_isPrincipal_of_injectiveDimension_eq_ringKrullDim [IsNoetherianRing R] (n : ℕ)
    (h1 : injectiveDimension (ModuleCat.of R R) = n) (h2 : ringKrullDim R = n) :
    (⊤ : Submodule R (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R))
      (ModuleCat.of R R) n)).IsPrincipal := by
  have : IsGorensteinLocalRing R := by
    rw [isGorensteinLocalRing_def, h1]
    exact WithBot.coe_inj.not.mpr (ENat.natCast_ne_top _)
  have : IsCohenMacaulayLocalRing R := isCohenMacaulayLocalRing_of_isGorensteinLocalRing R
  have deptheq : IsLocalRing.depth (ModuleCat.of R R) = n := by
    rw [← WithBot.coe_inj, ← (isCohenMacaulayLocalRing_def R).mp ‹_›, h2]
    rfl
  rw [IsLocalRing.depth_eq_sSup_length_isRegular] at deptheq
  rcases Set.mem_of_eq_of_mem deptheq.symm (@ENat.sSup_mem_of_nonempty_of_lt_top _
    (by use 0, []; simpa using IsRegular.nil _ _)
    (lt_of_eq_of_lt deptheq (ENat.natCast_lt_top n))) with ⟨rs, reg, mem, len⟩
  have := (quotient_regular_isGorenstein_iff_isGorenstein R rs reg).mp ‹_›
  have netop : Ideal.ofList rs ≠ ⊤ :=
    (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top') (Ideal.span_le.mpr fun r hr ↦ mem r hr))
  rw [← Nat.cast_inj.mp len, ext_isPrincipal_iff rs reg mem, linearMap_isPrincipal_iff _ netop]
  have : IsNoetherianRing (R ⧸ Ideal.ofList rs) :=
    isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
  have h2' : ringKrullDim (R ⧸ Ideal.ofList rs) = 0 := by
    rw [← ENat.WithBot.add_natCast_cancel (c := rs.length), zero_add,
      ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs reg, Nat.cast_inj.mp len, h2]
  exact hom_isPrincipal_of_injectiveDimension_eq_ringKrullDim_eq_zero
    ((injectiveDimension_eq_ringKrullDim_of_isGorensteinLocalRing _).trans h2') h2'

set_option backward.isDefEq.respectTransparency false in
variable (R) in
lemma injective_of_isPrincipal [IsArtinianRing R]
    (h : (⊤ : Submodule R (R ⧸ maximalIdeal R →ₗ[R] R)).IsPrincipal) :
    Injective (ModuleCat.of R R) := by
  have leneq1' : Module.length R (R ⧸ maximalIdeal R) = 1 :=
    length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out)
  have leneq1 : Module.length R (R ⧸ maximalIdeal R →ₗ[R] R) = 1 := by
    rcases h with ⟨f, hf⟩
    have surj' : Function.Surjective (LinearMap.toSpanSingleton R _ f) := by
      rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton, ← hf]
    let e := LinearMap.quotKerEquivOfSurjective _ surj'
    have Ker : LinearMap.ker (LinearMap.toSpanSingleton R _ f) = maximalIdeal R := by
      apply le_antisymm
      · apply IsLocalRing.le_maximalIdeal
        simp only [ne_eq, LinearMap.ker_eq_top]
        by_contra eq0
        have : f = 0 := by
          rw [← LinearMap.toSpanSingleton_apply_one R _ f, eq0, LinearMap.zero_apply]
        let _ := quotient_maximal_hom_nontrivial R
        absurd hf
        simp [this]
      · intro x hx
        simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        apply LinearMap.ext (fun y ↦ ?_)
        rw [LinearMap.smul_apply, ← map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul, map_zero]
    rw [← e.length_eq, Ker, leneq1']
  have lenle (M : Type u) [AddCommGroup M] [Module R M] [fin : Module.Finite R M] :
    Module.length R (M →ₗ[R] R) ≤ Module.length R M := by
    induction fin using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime
    · simp
    · rename_i N _ _ _ p e
      rw [Ring.KrullDimLE.eq_maximalIdeal_of_isPrime p.asIdeal] at e
      rw [(e.congrLeft R R).length_eq, e.length_eq, leneq1, leneq1']
    · rename_i N1 _ _ _ N2 _ _ _ N3 _ _ _ f g inj surj exac len1 len3
      rw [Module.length_eq_add_of_exact f g inj surj exac]
      apply le_trans _ (add_le_add len1 len3)
      let f' := (f.lcomp R R).rangeRestrict
      let g' := g.lcomp R R
      have : Function.Exact g' f' := by
        simp only [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, f', g']
        rw [← LinearMap.exact_iff]
        exact LinearMap.exact_lcomp_of_exact_of_surjective R exac surj
      have hlen : Module.length R (N2 →ₗ[R] R) = Module.length R (N3 →ₗ[R] R) +
          Module.length R ↥(LinearMap.range (LinearMap.lcomp R R f)) :=
        Module.length_eq_add_of_exact g' f' (LinearMap.lcomp_injective_of_surjective _ surj)
          (LinearMap.surjective_rangeRestrict _) this
      rw [hlen, add_comm (Module.length R (N3 →ₗ[R] R))]
      exact add_le_add_left (Module.length_le_of_injective _ (Submodule.subtype_injective _)) _
  have exac := (LinearMap.exact_subtype_mkQ (maximalIdeal R))
  have surj : Function.Surjective ((maximalIdeal R).subtype.lcomp R R) := by
    rw [← LinearMap.range_eq_top]
    by_contra ne
    let f := (maximalIdeal R).mkQ.lcomp R R
    let g := ((maximalIdeal R).subtype.lcomp R R).rangeRestrict
    have : Function.Exact f g := by
      simp only [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, f, g]
      rw [← LinearMap.exact_iff]
      exact LinearMap.exact_lcomp_of_exact_of_surjective R exac (Submodule.mkQ_surjective _)
    have leneq : Module.length R (R →ₗ[R] R) = Module.length R ((R ⧸ maximalIdeal R) →ₗ[R] R) +
        Module.length R ↥(LinearMap.range (LinearMap.lcomp R R (maximalIdeal R).subtype)) :=
      Module.length_eq_add_of_exact f g (LinearMap.lcomp_injective_of_surjective _
        (Submodule.mkQ_surjective _)) (LinearMap.surjective_rangeRestrict _) this
    rw [(LinearMap.ringLmapEquivSelf R R R).length_eq, Module.length_eq_add_of_exact _ _
      (maximalIdeal R).subtype_injective (maximalIdeal R).mkQ_surjective exac,
      leneq1, leneq1', add_comm 1, WithTop.add_right_inj WithTop.one_ne_top] at leneq
    exact (lt_of_lt_of_le (Submodule.length_lt ne) (lenle (maximalIdeal R))).ne leneq.symm
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom (maximalIdeal R).subtype)
      (ModuleCat.ofHom (maximalIdeal R).mkQ) (by
      rw [← ModuleCat.ofHom_comp, exac.linearMap_comp_eq_zero]
      rfl )
  have S_exact : S.ShortExact := {
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr exac
    mono_f := (ModuleCat.mono_iff_injective S.f).mpr (maximalIdeal R).subtype_injective
    epi_g := (ModuleCat.epi_iff_surjective S.g).mpr (maximalIdeal R).mkQ_surjective }
  have exac1 := Ext.contravariant_sequence_exact₁' S_exact (ModuleCat.of R R) 0 1 (add_zero 1)
  have exac2 := Ext.contravariant_sequence_exact₃' S_exact (ModuleCat.of R R) 0 1 (add_zero 1)
  have inj : Function.Injective ((Ext.mk₀ S.g).precomp (ModuleCat.of R R) (zero_add 1)) := by
    apply (AddCommGrpCat.mono_iff_injective _).mp (exac2.mono_g (exac1.epi_f_iff.mp ?_))
    simp only [AddCommGrpCat.epi_iff_surjective, AddCommGrpCat.hom_ofHom, S]
    intro e
    rcases (Ext.mk₀_bijective _ _).2 e with ⟨e', he'⟩
    rcases surj e'.hom with ⟨f', hf'⟩
    rw [LinearMap.lcomp_apply'] at hf'
    use Ext.mk₀ (ModuleCat.ofHom f')
    simp [← he', ← ModuleCat.ofHom_comp, hf']
  apply ModuleCat.injective_of_subsingleton_ext_quotient_one _ (fun I ↦ ?_)
  apply ext_subsingleton_of_support_subset
  intro p _
  rw [Set.mem_ofPred_eq, Ring.KrullDimLE.eq_maximalIdeal_of_isPrime p.asIdeal]
  apply (((extFunctor _).mapIso (Shrink.linearEquiv.{u} R (R ⧸ maximalIdeal R)).toModuleIso.op).app
    (ModuleCat.of R R)).symm.addCommGroupIsoToAddEquiv.subsingleton_congr.mpr
  have : Subsingleton (Ext.{u} (ModuleCat.of R R) (ModuleCat.of R R) 1) :=
    HasProjectiveDimensionLT.subsingleton (ModuleCat.of R R) 1 1 (le_refl 1) (ModuleCat.of R R)
  exact inj.subsingleton

lemma isGorensteinLocalRing_iff_exists [IsNoetherianRing R] :
    IsGorensteinLocalRing R ↔ ∃ n, ∀ i ≥ n, Subsingleton
    (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R) i) := by
  have (a : WithBot ℕ∞) : a ≠ ⊤ ↔ ∃ (n : ℕ), a < n := by
    induction a with
    | bot => simp
    | coe a =>
      induction a with
      | top => simp
      | coe a => simpa [- ENat.WithBot.coe_eq_natCast] using ⟨a + 1, Nat.cast_lt.mpr (lt_add_one a)⟩
  simp only [isGorensteinLocalRing_def, this, ge_iff_le]
  apply exists_congr (fun n ↦ ?_)
  rw [injectiveDimension_lt_iff_of_finite (ModuleCat.of R R) n]
  congr! 2
  exact (((extFunctor _).mapIso (Shrink.linearEquiv.{u} R (R ⧸ maximalIdeal R)).toModuleIso.op).app
    (ModuleCat.of R R)).symm.addCommGroupIsoToAddEquiv.subsingleton_congr

set_option backward.isDefEq.respectTransparency false in
theorem isGroensteinLocalRing_tfae [IsNoetherianRing R] (n : ℕ) (h : ringKrullDim R = n) :
    [IsGorensteinLocalRing R, injectiveDimension (ModuleCat.of R R) = n,
     (∀ i ≠ n, Subsingleton (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R) i)) ∧
     (⊤ : Submodule R (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R)
      n)).IsPrincipal,
     ∃ i > n, Subsingleton (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R) i),
     (∀ i < n, Subsingleton (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R) i)) ∧
     (⊤ : Submodule R (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R R)
      n)).IsPrincipal,
     IsCohenMacaulayLocalRing R ∧ (⊤ : Submodule R (Ext.{u} (ModuleCat.of R (R ⧸ maximalIdeal R))
      (ModuleCat.of R R) n)).IsPrincipal,
     IsCohenMacaulayLocalRing R ∧ ∀ {J : Ideal R}, maximalIdeal R ∈ J.minimalPrimes →
      J.spanFinrank = n → J.isIrreducible,
     IsCohenMacaulayLocalRing R ∧ ∃ J : Ideal R, maximalIdeal R ∈ J.minimalPrimes ∧
      J.spanFinrank = n ∧ J.isIrreducible
     ].TFAE := by
  tfae_have 1 → 2 := by
    intro
    rw [← h]
    apply injectiveDimension_eq_ringKrullDim_of_isGorensteinLocalRing
  tfae_have 2 → 3 := by
    intro injdim
    have : IsGorensteinLocalRing R := by
      rw [isGorensteinLocalRing_def, injdim]
      exact WithBot.coe_inj.not.mpr (ENat.natCast_ne_top n)
    have : IsCohenMacaulayLocalRing R := isCohenMacaulayLocalRing_of_isGorensteinLocalRing R
    refine ⟨fun i hi ↦ ?_, ext_isPrincipal_of_injectiveDimension_eq_ringKrullDim n injdim h⟩
    rcases hi.lt_or_gt with lt|gt
    · have lt' : i < IsLocalRing.depth (ModuleCat.of R R) := by
        apply lt_of_lt_of_eq (ENat.natCast_lt_natCast.mpr lt)  (WithBot.coe_inj.mp _)
        exact h.symm.trans ((isCohenMacaulayLocalRing_def R).mp ‹_›)
      apply (((extFunctor _).mapIso
        (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).toModuleIso.op).app
        (ModuleCat.of R R)).symm.addCommGroupIsoToAddEquiv.subsingleton_congr.mp
      exact ModuleCat.subsingleton_ext_of_lt_depth lt'
    · have : HasInjectiveDimensionLE (ModuleCat.of R R) n := by
        simp [← injectiveDimension_le_iff, injdim]
      exact HasInjectiveDimensionLT.subsingleton (ModuleCat.of R R) (n + 1) i gt _
  tfae_have 3 → 4 := fun ⟨h, _⟩ ↦ ⟨n + 1, ⟨lt_add_one n, h _ (Nat.succ_ne_self n)⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨k, kgt, hk⟩
    exact isGorensteinLocalRing_of_exists k (by simpa [h] using kgt) hk
  tfae_have 3 → 5 := fun ⟨nesub, prin⟩ ↦ ⟨fun i hi ↦ nesub i hi.ne, prin⟩
  tfae_have 5 → 6 := by
    refine fun ⟨ltsub, prin⟩ ↦ ⟨?_, prin⟩
    apply isCohenMacaulayLocalRing_of_ringKrullDim_le_depth
    rw [h]
    apply WithBot.coe_le_coe.mpr (le_sSup ?_)
    intro i hi
    apply (((extFunctor _).mapIso (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).toModuleIso.op).app
      (ModuleCat.of R R)).symm.addCommGroupIsoToAddEquiv.subsingleton_congr.mpr
    exact ltsub i (Nat.cast_lt.mp hi)
  tfae_have 6 → 7 := by
    refine fun ⟨CM, prin⟩ ↦ ⟨CM, fun {J} maxmin spanrank ↦ ?_⟩
    have : Nontrivial (R ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top') maxmin.1.2)
    have : IsLocalRing (R ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have : IsArtinianRing (R ⧸ J) := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J maxmin
    rcases generators_toList_isRegular_of_spanFinrank_eq J maxmin (by simp [spanrank, h]) with
      ⟨rs, len, gen, reg⟩
    have len' : rs.length = n := Nat.cast_inj.mp (len.trans h)
    have mem : ∀ x ∈ rs, x ∈ maximalIdeal R := fun x hx ↦
      le_of_eq_of_le gen maxmin.1.2 ((Ideal.mem_span x).mpr fun p a ↦ a hx)
    rw [← len', ext_isPrincipal_iff rs reg mem, gen,
      linearMap_isPrincipal_iff J (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top') maxmin.1.2)] at prin
    rw [Ideal.irreducible_iff_bot_irreducible, Ideal.bot_isIrreducible_iff_isPrincipal]
    exact prin
  tfae_have 7 → 8 := by
    refine fun ⟨CM, irr⟩ ↦ ⟨CM, ?_⟩
    --existence of parameter ideal
    rcases Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal R) with ⟨S, min, hS⟩
    have : (Ideal.span (S : Set R)).spanFinrank = n := by
      have hteq : (maximalIdeal R).height = n := by
        rw [← WithBot.coe_inj, IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]
        rfl
      apply le_antisymm
      · apply le_of_le_of_eq (Submodule.spanFinrank_span_le_ncard_of_finite S.finite_toSet)
        simpa [← ENat.natCast_inj, hS] using hteq
      · rw [← ENat.natCast_le_natCast, ← hteq]
        apply le_of_le_of_eq (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ min)
        simpa [Submodule.fg_iff_spanRank_eq_spanFinrank] using!
          (isNoetherianRing_iff_ideal_fg R).mp ‹_› _
    use Ideal.span (S : Set R)
    exact ⟨min, this, irr min this⟩
  tfae_have 8 → 1 := by
    refine fun ⟨CM, ⟨J, maxmin, spanrank, irr⟩⟩ ↦ ?_
    have : Nontrivial (R ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top') maxmin.1.2)
    have : IsLocalRing (R ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have : IsArtinianRing (R ⧸ J) := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J maxmin
    rcases generators_toList_isRegular_of_spanFinrank_eq J maxmin (by simp [spanrank, h]) with
      ⟨rs, len, gen, reg⟩
    rw [Ideal.irreducible_iff_bot_irreducible, Ideal.bot_isIrreducible_iff_isPrincipal] at irr
    have inj := injective_of_isPrincipal (R ⧸ J) irr
    rw [quotient_regular_isGorenstein_iff_isGorenstein R rs reg, gen, isGorensteinLocalRing_def]
    apply ne_top_of_le_ne_top (WithBot.coe_inj.not.mpr ENat.zero_ne_top)
    exact (injectiveDimension_le_iff _ _).mpr inferInstance
  tfae_finish
