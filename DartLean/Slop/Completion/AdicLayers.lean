module

public import Mathlib.RingTheory.Regular.Flat
public import TauCeti.RingTheory.Length.SMulTop
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.CohenMacaulay.RegularSequence
public import TauCeti.RingTheory.LocalRing.SystemOfParameters
public import TauCeti.RingTheory.Regular.Monomial
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Module.LocalizedModule.DirectSum
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import TauCeti.RingTheory.LocalRing.Module

@[expose] public section

/-! # Adic filtrations and localized graded pieces -/

section

/-! ## Length after cutting adic layers

A sequence that is weakly regular on every graded piece of a finite filtration
preserves the associated short exact sequences after reduction. For free
graded pieces over the base quotient, each resulting length is the free rank
times the length of the base quotient after the cut.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open Ideal RingTheory.Sequence Function

open IsLocalRing in
/-- In a Noetherian local ring, a regular sequence in the maximal ideal extends
to a system of parameters by lifting parameters of its quotient. -/
theorem exists_systemOfParameters_append_of_regular {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (xs : List R) (hreg : IsRegular R xs)
    (hxm : ∀ x ∈ xs, x ∈ maximalIdeal R) :
    ∃ ys : List R, TauCeti.IsSystemOfParameters R (xs ++ ys) := by
  let I := Ideal.ofList xs
  let S := R ⧸ I
  let π := Ideal.Quotient.mk I
  have hI : I ≤ maximalIdeal R := Ideal.span_le.mpr hxm
  let : Nontrivial S :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  let : IsLocalRing S := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  let : IsNoetherianRing S := isNoetherianRing_of_surjective R S π Ideal.Quotient.mk_surjective
  obtain ⟨zs, hz⟩ := TauCeti.exists_isSystemOfParameters S
  obtain ⟨ys, hys⟩ := (Ideal.Quotient.mk_surjective (I := I)).list_map zs
  have hdim := Module.supportDim_add_length_eq_supportDim_of_isRegular xs hreg
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Module.supportDim_quotient_eq_ringKrullDim,
    Module.supportDim_self_eq_ringKrullDim] at hdim
  have hm : (maximalIdeal R).map π = maximalIdeal S := by
    refine eq_maximalIdeal ?_
    apply (Ideal.map_eq_top_or_isMaximal_of_surjective (f := π)
      Ideal.Quotient.mk_surjective (maximalIdeal.isMaximal R)).resolve_left
    intro ht
    have hh := Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective (maximalIdeal R)
    rw [ht, Ideal.comap_top, show RingHom.ker π = I from Ideal.mk_ker,
      sup_eq_left.mpr hI] at hh
    exact (maximalIdeal.isMaximal R).ne_top hh.symm
  have hysMap : (Ideal.ofList ys).map π = Ideal.ofList zs := by
    rw [Ideal.map_ofList, hys]
  refine ⟨ys, ⟨?_, ?_⟩⟩
  · have hl := hz.length_eq
    rw [← hys, List.length_map] at hl
    rw [List.length_append, Nat.cast_add, hl, add_comm]
    exact hdim
  · rw [Ideal.ofList_append]
    change (I ⊔ Ideal.ofList ys).radical = maximalIdeal R
    apply le_antisymm ?_ ?_
    · apply (Ideal.radical_mono (sup_le hI ?_)).trans_eq (maximalIdeal.isMaximal R).isPrime.radical
      intro x hx
      have hh := Ideal.mem_map_of_mem π hx
      rw [hysMap] at hh
      have hxm' := hz.ofList_le_maximalIdeal hh
      rw [← hm] at hxm'
      have hpre : x ∈ ((maximalIdeal R).map π).comap π := hxm'
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
        show RingHom.ker π = I from Ideal.mk_ker, sup_eq_left.mpr hI] at hpre
    · intro x hx
      have hx' := Ideal.mem_map_of_mem π hx
      rw [hm, ← hz.radical_ofList_eq] at hx'
      obtain ⟨n, hn⟩ := hx'
      refine ⟨n, ?_⟩
      rw [← map_pow, ← hysMap] at hn
      have hpre : x ^ n ∈ ((Ideal.ofList ys).map π).comap π := hn
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
        show RingHom.ker π = I from Ideal.mk_ker, sup_comm] at hpre

open IsLocalRing in
/-- The extension is itself regular over a Cohen–Macaulay local ring. -/
theorem exists_regular_systemOfParameters_append {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hcm : Module.IsCohenMacaulay R R)
    (xs : List R) (hreg : IsRegular R xs) (hxm : ∀ x ∈ xs, x ∈ maximalIdeal R) :
    ∃ ys : List R, TauCeti.IsSystemOfParameters R (xs ++ ys) ∧ IsRegular R (xs ++ ys) := by
  obtain ⟨ys, hy⟩ := exists_systemOfParameters_append_of_regular xs hreg hxm
  refine ⟨ys, hy, hcm.isRegular_of_le_radical (fun _ hx => hy.mem_maximalIdeal hx) ?_ ?_⟩
  · rw [Module.annihilator_eq_bot.mpr inferInstance, sup_bot_eq, hy.radical_ofList_eq]
  · simpa only [Module.supportDim_self_eq_ringKrullDim] using hy.length_eq

section ShortExact

variable {R : Type*} [CommRing R] {M N P : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- Cutting a short exact sequence by a sequence weakly regular on its last term
preserves additivity of length. -/
theorem length_cut_add_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hf : Injective f)
    (hg : Surjective g) (hfg : Exact f g) {xs : List R} (hreg : IsWeaklyRegular P xs) :
    Module.length R (N ⧸ (Ideal.ofList xs • ⊤ : Submodule R N)) =
      Module.length R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) +
      Module.length R (P ⧸ (Ideal.ofList xs • ⊤ : Submodule R P)) := by
  induction xs generalizing M N P with
  | nil =>
    rw [Ideal.ofList_nil, Submodule.bot_smul, Submodule.bot_smul, Submodule.bot_smul]
    rw [(Submodule.quotEquivOfEqBot _ rfl).length_eq,
      (Submodule.quotEquivOfEqBot _ rfl).length_eq, (Submodule.quotEquivOfEqBot _ rfl).length_eq]
    exact Module.length_eq_add_of_exact f g hf hg hfg
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := (isWeaklyRegular_cons_iff P x xs).mp hreg
    have hex := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
      (f₁ := (0 : PUnit.{1} →ₗ[R] M)) ((LinearMap.exact_zero_iff_injective _ f).2 hf) hfg hx
    rw [LinearMap.map_zero, LinearMap.exact_zero_iff_injective] at hex
    have hl := ih hex (QuotSMulTop.map_surjective x hg) (QuotSMulTop.map_exact x hfg hg) hxs
    rw [(Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N x xs).length_eq,
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x xs).length_eq,
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner P x xs).length_eq]
    exact hl

end ShortExact

section FreeLayers

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [Module.Free S M] [Module.Finite S M]

/-- Reducing a finite free layer contributes its rank times the length of the
reduced coefficient ring, with lengths measured over the original ring. -/
theorem length_cut_of_free [Nontrivial S] (xs : List R) :
    Module.length R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) =
      (Module.finrank S M : ℕ∞) *
        Module.length R (S ⧸ (Ideal.ofList xs • ⊤ : Submodule R S)) := by
  let e := (Module.finBasis S M).equivFun.restrictScalars R
  rw [TauCeti.length_quotient_smul_top_congr e, TauCeti.length_pi_quotient_smul_top]
  simp [nsmul_eq_mul]

omit [Module.Finite S M] in
/-- A weakly regular sequence on the coefficient ring is weakly regular on a
free layer, with the original scalars acting through the coefficient ring. -/
theorem isWeaklyRegular_of_free {xs : List R}
    (h : IsWeaklyRegular S (xs.map (algebraMap R S))) :
    IsWeaklyRegular M xs := by
  let e := TensorProduct.rid S M
  have hm := (e.isWeaklyRegular_congr _).mp (h.isWeaklyRegular_lTensor (M₂ := M))
  exact (isWeaklyRegular_map_algebraMap_iff S M xs).mp hm

end FreeLayers

section Layers

variable {R : Type*} [CommRing R] (P : Ideal R)

/-- An adic graded piece viewed inside the next adic quotient. -/
abbrev adicLayer (n : ℕ) : Ideal (R ⧸ P ^ (n + 1)) :=
  (P ^ n).map (Ideal.Quotient.mk (P ^ (n + 1)))

/-- The layer occurring in the truncation exact sequence is precisely the
degree piece of the associated graded algebra. -/
noncomputable def gradedPieceEquivAdicLayer (n : ℕ) :
    P.GradedPiece n ≃ₗ[R] adicLayer P n := by
  let f := (Algebra.linearMap R (R ⧸ P ^ (n + 1))).domRestrict (P ^ n)
  have hk : f.ker = Submodule.comap (P ^ n).subtype (P ^ (n + 1)) := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hr : f.range = (adicLayer P n).restrictScalars R := by
    rw [LinearMap.range_domRestrict]
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (∃ b ∈ P ^ n, Ideal.Quotient.mk (P ^ (n + 1)) b =
      Ideal.Quotient.mk (P ^ (n + 1)) a) ↔ _
    rw [adicLayer, Submodule.restrictScalars_mem,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))

private def adicTruncation (n : ℕ) : (R ⧸ P ^ (n + 1)) →ₗ[R] (R ⧸ P ^ n) :=
  (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right n.le_succ)).toLinearMap

private theorem adicTruncation_surjective (n : ℕ) : Surjective (adicTruncation P n) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right n.le_succ)

private theorem adicLayer_exact (n : ℕ) :
    Exact ((adicLayer P n).restrictScalars R).subtype (adicTruncation P n) := by
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (P ^ n) a = 0 ↔
    Ideal.Quotient.mk (P ^ (n + 1)) a ∈ LinearMap.range ((adicLayer P n).restrictScalars R).subtype
  rw [Submodule.range_subtype]
  change Ideal.Quotient.mk (P ^ n) a = 0 ↔ Ideal.Quotient.mk (P ^ (n + 1)) a ∈ adicLayer P n
  rw [Ideal.Quotient.eq_zero_iff_mem, adicLayer,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨fun ha => ⟨a, ha, rfl⟩, ?_⟩
  rintro ⟨b, hb, hab⟩
  have hba := Ideal.Quotient.eq.mp hab
  exact sub_sub_cancel b a ▸ (P ^ n).sub_mem hb (Ideal.pow_le_pow_right n.le_succ hba)

/-- Weak regularity on all adic layers gives weak regularity on every truncation. -/
theorem isWeaklyRegular_adicQuotient {xs : List R}
    (hreg : ∀ n : ℕ, IsWeaklyRegular (adicLayer P n) xs) (n : ℕ) :
    IsWeaklyRegular (R ⧸ P ^ n) xs := by
  induction n with
  | zero =>
    have : Subsingleton (R ⧸ P ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact ⟨fun _ _ => fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    exact isWeaklyRegular_of_exact (Submodule.injective_subtype _) (adicLayer_exact P n)
      (adicTruncation_surjective P n) (hreg n) ih

/-- After a sequence weakly regular on each layer, the lengths of adic truncations
are the corresponding sums of the reduced layer lengths. -/
theorem length_cut_adicQuotient_succ {xs : List R}
    (hreg : ∀ n : ℕ, IsWeaklyRegular (adicLayer P n) xs) (n : ℕ) :
    Module.length R ((R ⧸ P ^ (n + 1)) ⧸
        (Ideal.ofList xs • ⊤ : Submodule R (R ⧸ P ^ (n + 1)))) =
      Module.length R (↥(adicLayer P n) ⧸ (Ideal.ofList xs • ⊤ : Submodule R (adicLayer P n))) +
      Module.length R ((R ⧸ P ^ n) ⧸ (Ideal.ofList xs • ⊤ : Submodule R (R ⧸ P ^ n))) :=
  length_cut_add_of_exact (Submodule.injective_subtype _) (adicTruncation_surjective P n)
    (adicLayer_exact P n) (isWeaklyRegular_adicQuotient P hreg n)

/-- The length recurrence across all the truncations of a weakly regularly cut
filtration. -/
theorem length_cut_adicQuotient_eq_sum {xs : List R}
    (hreg : ∀ n : ℕ, IsWeaklyRegular (adicLayer P n) xs) (n : ℕ) :
    Module.length R ((R ⧸ P ^ n) ⧸ (Ideal.ofList xs • ⊤ : Submodule R (R ⧸ P ^ n))) =
      ∑ j ∈ Finset.range n,
        Module.length R (↥(adicLayer P j) ⧸ (Ideal.ofList xs • ⊤ : Submodule R (adicLayer P j))) := by
  induction n with
  | zero =>
    have : Subsingleton (R ⧸ P ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    rw [Module.length_eq_zero, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [length_cut_adicQuotient_succ P hreg n, ih, Finset.sum_range_succ, add_comm]

universe v

/-- A common length ratio on the individual layers gives the same ratio on
every adic truncation. The two filtrations can be over different coefficient rings. -/
theorem length_cut_adicQuotient_eq_mul {S : Type v} [CommRing S] (Q : Ideal S)
    {xs : List R} (hreg : ∀ n : ℕ, IsWeaklyRegular (adicLayer P n) xs)
    (c : ℕ∞) (hLayer : ∀ n : ℕ,
      Module.length R (↥(adicLayer P n) ⧸ (Ideal.ofList xs • ⊤ : Submodule R (adicLayer P n))) =
        c * Module.length S (adicLayer Q n)) (n : ℕ) :
    Module.length R ((R ⧸ P ^ n) ⧸ (Ideal.ofList xs • ⊤ : Submodule R (R ⧸ P ^ n))) =
      c * Module.length S (S ⧸ Q ^ n) := by
  have hsum := length_cut_adicQuotient_eq_sum Q (xs := []) (fun n => IsWeaklyRegular.nil S _) n
  have h0 (M : Type v) [AddCommGroup M] [Module S M] :
      Module.length S (M ⧸ (Ideal.ofList ([] : List S) • ⊤ : Submodule S M)) =
        Module.length S M := by
    refine (Submodule.quotEquivOfEqBot _ ?_).length_eq
    rw [Ideal.ofList_nil, Submodule.bot_smul]
  have hsum' : Module.length S (S ⧸ Q ^ n) =
      ∑ j ∈ Finset.range n, Module.length S (adicLayer Q j) :=
    ((h0 _).symm.trans hsum).trans (Finset.sum_congr rfl fun j _ => h0 ↥(adicLayer Q j))
  rw [length_cut_adicQuotient_eq_sum P hreg n, hsum', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hLayer j

end Layers

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Localization of the transverse adic layers

The degreewise map on adic graded pieces localizes the underlying module.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open Ideal

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (P : Ideal R)

/-- The map on an associated graded piece induced by localization. -/
noncomputable def localizedGradedPieceMap (n : ℕ) :
    P.GradedPiece n →ₗ[R] (P.map (algebraMap R S)).GradedPiece n :=
  let g := Ideal.gradedPieceMap (I := P) (algebraMap R S) Ideal.le_comap_map n
  ⟨g.toAddHom, fun a x => (g.map_smulₛₗ a x).trans (IsScalarTower.algebraMap_smul S a (g x))⟩

/-- Extending the adic filtration to a localization localizes each graded piece. -/
theorem isLocalizedModule_gradedPieceMap (n : ℕ) :
    IsLocalizedModule M (localizedGradedPieceMap (S := S) P n) := by
  let Q := P.map (algebraMap R S)
  let f := localizedGradedPieceMap (S := S) P n
  have he (x : ↥(P ^ n)) :
      f (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (⟨algebraMap R S x, Ideal.map_mem_pow_of_le_comap _
          Ideal.le_comap_map x.property⟩ : ↥(Q ^ n)) := by
    exact Ideal.gradedPieceMap_mk (algebraMap R S) Ideal.le_comap_map x
  change IsLocalizedModule M f
  constructor
  · intro s
    have h := (IsLocalization.map_units S s).map
      (Algebra.lsmul R R (Q.GradedPiece n)).toRingHom
    change IsUnit (Algebra.lsmul R R (Q.GradedPiece n) (algebraMap R S s)) at h
    have hh := (Algebra.lsmul (A := S) R R (Q.GradedPiece n)).commutes (s : R)
    exact hh ▸ h
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hy : (y : S) ∈ (P ^ n).map (algebraMap R S) := by
      rw [Ideal.map_pow]
      exact y.property
    obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hy
    refine ⟨⟨Submodule.Quotient.mk x, s⟩, ?_⟩
    change (s : R) • (Submodule.Quotient.mk y : Q.GradedPiece n) = f (Submodule.Quotient.mk x)
    rw [he, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_smul S (s : R) (y : S)).symm.trans (by
      rw [smul_eq_mul, mul_comm, hxs])
  · intro x y hxy
    have hz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz'⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    rw [← hz', he, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply] at hz
    have hzMap : algebraMap R S (z : R) ∈ (P ^ (n + 1)).map (algebraMap R S) := by
      rw [Ideal.map_pow]
      exact hz
    obtain ⟨s, hs, hsz⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S _ _).mp hzMap
    refine ⟨⟨s, hs⟩, ?_⟩
    apply sub_eq_zero.mp
    change s • x - s • y = 0
    rw [← smul_sub, ← hz', ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hsz

/-- The descended algebra structure for the localized quotient. -/
@[reducible] def localizedQuotientAlgebra :
    Algebra (R ⧸ P) (S ⧸ P.map (algebraMap R S)) :=
  (Ideal.quotientMap _ (algebraMap R S) Ideal.le_comap_map).toAlgebra

local instance : Algebra (R ⧸ P) (S ⧸ P.map (algebraMap R S)) :=
  localizedQuotientAlgebra P

/-- Quotienting a localization is localization of the quotient at the image submonoid. -/
theorem isLocalization_localizedQuotient :
    IsLocalization (M.map (Ideal.Quotient.mk P)) (S ⧸ P.map (algebraMap R S)) := by
  refine IsLocalization.of_surjective M S (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective ?_ ?_
  · rfl
  · rw [Ideal.mk_ker, Ideal.mk_ker]

/-- The map of associated graded rings induced by localization, linear over the
coefficient ring of the source. -/
noncomputable def localizedAssociatedGradedMap :
    let Q := P.map (algebraMap R S)
    let : Module (R ⧸ P) Q.AssociatedGraded :=
      Module.compHom Q.AssociatedGraded (algebraMap (R ⧸ P) (S ⧸ Q))
    P.AssociatedGraded →ₗ[R ⧸ P] Q.AssociatedGraded := by
  let Q := P.map (algebraMap R S)
  let : Module (R ⧸ P) Q.AssociatedGraded :=
    Module.compHom Q.AssociatedGraded (algebraMap (R ⧸ P) (S ⧸ Q))
  let f := Ideal.AssociatedGraded.map (algebraMap R S) (I := P) Ideal.le_comap_map
  refine ⟨f.toAddMonoidHom, ?_⟩
  intro a x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change f ((Ideal.Quotient.mk P a) • x) = (Ideal.Quotient.mk Q (algebraMap R S a)) • f x
  simp only [Algebra.smul_def, Ideal.AssociatedGraded.algebraMap_quotient_mk, map_mul]
  rw [Ideal.AssociatedGraded.map_algebraMap, Ideal.AssociatedGraded.algebraMap_quotient_mk (I := Q)]

/-- Associated graded algebras commute with localization as modules over their
coefficient rings. -/
theorem isLocalizedModule_associatedGraded :
    let Q := P.map (algebraMap R S)
    let : Module (R ⧸ P) Q.AssociatedGraded :=
      Module.compHom Q.AssociatedGraded (algebraMap (R ⧸ P) (S ⧸ Q))
    IsLocalizedModule (M.map (Ideal.Quotient.mk P))
      (localizedAssociatedGradedMap (S := S) P) := by
  let Q := P.map (algebraMap R S)
  let : Module (R ⧸ P) Q.AssociatedGraded :=
    Module.compHom Q.AssociatedGraded (algebraMap (R ⧸ P) (S ⧸ Q))
  let g := localizedAssociatedGradedMap (S := S) P
  let : IsScalarTower R (R ⧸ P) Q.AssociatedGraded :=
    IsScalarTower.of_algebraMap_smul fun a x => by
      change (algebraMap S (S ⧸ Q) (algebraMap R S a)) • x = a • x
      exact (IsScalarTower.algebraMap_smul (S ⧸ Q) (algebraMap R S a) x).trans
        (IsScalarTower.algebraMap_smul S a x)
  change IsLocalizedModule (Algebra.algebraMapSubmonoid (R ⧸ P) M) g
  apply (IsLocalizedModule.restrictScalars_iff M g).mpr
  let (i : ℕ) : IsLocalizedModule M (localizedGradedPieceMap (S := S) P i) :=
    isLocalizedModule_gradedPieceMap M P i
  have hh : g.restrictScalars R = DirectSum.lmap (localizedGradedPieceMap (S := S) P) := by
    apply LinearMap.ext
    intro x
    ext i
    exact Ideal.AssociatedGraded.map_apply (algebraMap R S) Ideal.le_comap_map x i |>.trans
      (DirectSum.lmap_apply (localizedGradedPieceMap (S := S) P) x i).symm
  rw [hh]
  infer_instance

include M in
/-- Localizing the coefficient ring preserves finite type of the associated
graded algebra. -/
theorem finiteType_localizedAssociatedGraded [Algebra.FiniteType (R ⧸ P) P.AssociatedGraded] :
    Algebra.FiniteType (S ⧸ P.map (algebraMap R S)) (P.map (algebraMap R S)).AssociatedGraded := by
  let Q := P.map (algebraMap R S)
  let U := R ⧸ P
  let V := S ⧸ Q
  let G := P.AssociatedGraded
  let H := Q.AssociatedGraded
  let : Algebra U H := Algebra.compHom H (algebraMap U V)
  let : IsScalarTower U V H := IsScalarTower.of_algebraMap_eq' rfl
  let f : G →ₐ[U] H :=
    { Ideal.AssociatedGraded.map (algebraMap R S) (I := P) Ideal.le_comap_map with
      commutes' := fun a => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.AssociatedGraded.map (algebraMap R S) Ideal.le_comap_map
          (algebraMap U G (Ideal.Quotient.mk P b)) =
          algebraMap V H (Ideal.Quotient.mk Q (algebraMap R S b))
        rw [Ideal.AssociatedGraded.algebraMap_quotient_mk (I := P),
          Ideal.AssociatedGraded.algebraMap_quotient_mk (I := Q),
          Ideal.AssociatedGraded.map_algebraMap] }
  have hf : f.toLinearMap = localizedAssociatedGradedMap (S := S) P :=
    LinearMap.ext fun _ => rfl
  let : IsLocalization (M.map (Ideal.Quotient.mk P)) V := isLocalization_localizedQuotient (S := S) M P
  let : IsLocalizedModule (M.map (Ideal.Quotient.mk P)) f.toLinearMap :=
    hf.symm ▸ isLocalizedModule_associatedGraded (S := S) M P
  have hb := IsLocalizedModule.isBaseChange (M.map (Ideal.Quotient.mk P)) V f.toLinearMap
  let F := f.liftEquiv U V G H
  have hF : F.toLinearMap = hb.equiv.toLinearMap := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y => exact (AlgHom.liftEquiv_tmul f x y).trans (hb.equiv_tmul x y).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  let : Algebra.FiniteType U G := inferInstanceAs (Algebra.FiniteType (R ⧸ P) P.AssociatedGraded)
  let : Algebra.FiniteType V (TensorProduct U V G) := Algebra.FiniteType.baseChange (R := U) (A := G) V
  apply Algebra.FiniteType.of_surjective F
  change Function.Surjective F.toLinearMap
  rw [hF]
  exact hb.equiv.surjective

/-- At a prime in the free locus of the normal cone, the localized associated
graded algebra is free over its coefficient ring. -/
theorem free_localizedAssociatedGraded (p : PrimeSpectrum (R ⧸ P))
    (hM : M.map (Ideal.Quotient.mk P) = p.asIdeal.primeCompl)
    (hp : p ∈ Module.freeLocus (R ⧸ P) P.AssociatedGraded) :
    Module.Free (S ⧸ P.map (algebraMap R S)) (P.map (algebraMap R S)).AssociatedGraded := by
  let Q := P.map (algebraMap R S)
  let U := R ⧸ P
  let V := S ⧸ Q
  let : Module U Q.AssociatedGraded :=
    Module.compHom Q.AssociatedGraded (algebraMap U V)
  let : IsScalarTower U V Q.AssociatedGraded := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hloc := isLocalization_localizedQuotient (S := S) M P
  rw [hM] at hloc
  have hmod := isLocalizedModule_associatedGraded (S := S) M P
  rw [hM] at hmod
  exact (Module.mem_freeLocus_of_isLocalization p V Q.AssociatedGraded (localizedAssociatedGradedMap (S := S) P)).mp hp

end

section Coefficients

noncomputable local instance (priority := high) agCoefficientModule {R : Type*} [CommRing R] (P : Ideal R) :
    Module (R ⧸ P) P.AssociatedGraded := Algebra.toModule

noncomputable local instance (priority := high) agCoefficientSMul {R : Type*} [CommRing R]
    (P : Ideal R) : SMul (R ⧸ P) P.AssociatedGraded := Algebra.toSMul

variable {R : Type*} [CommRing R] (P : Ideal R)

/-- An adic graded piece is annihilated by the defining ideal. -/
theorem gradedPiece_isTorsionBySet (n : ℕ) :
    Module.IsTorsionBySet R (P.GradedPiece n) (P : Set R) := by
  apply (Module.isTorsionBySet_quotient_iff _ _).mpr
  intro x r hr
  change r * (x : R) ∈ P ^ (n + 1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul hr x.property

namespace AdicLayers

noncomputable scoped instance moduleGradedPieceQuotient (n : ℕ) :
    Module (R ⧸ P) (P.GradedPiece n) := (gradedPiece_isTorsionBySet P n).module

scoped instance scalarTowerGradedPieceQuotient (n : ℕ) :
    IsScalarTower R (R ⧸ P) (P.GradedPiece n) := (gradedPiece_isTorsionBySet P n).isScalarTower

end AdicLayers

open scoped AdicLayers

/-- Identify the external graded piece with the matching internal graded summand. -/
noncomputable def gradedPieceEquivGrade (n : ℕ) :
    P.GradedPiece n ≃ₗ[R ⧸ P] Ideal.AssociatedGraded.grade P n := by
  let f : P.GradedPiece n →ₗ[R ⧸ P] Ideal.AssociatedGraded.grade P n :=
    { toFun := fun x => ⟨DirectSum.of P.GradedPiece n x, Ideal.AssociatedGraded.of_mem_grade n x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun a x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        apply Subtype.ext
        simp only [RingHom.id_apply, Submodule.coe_smul]
        rw [Module.IsTorsionBySet.mk_smul (gradedPiece_isTorsionBySet P n)]
        exact (DirectSum.of_smul R n a x).trans
          (IsScalarTower.algebraMap_smul (R ⧸ P) a
            (DirectSum.of P.GradedPiece n x : P.AssociatedGraded)).symm }
  apply LinearEquiv.ofBijective f
  refine ⟨fun x y h => DirectSum.of_injective n (congrArg Subtype.val h), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := Ideal.AssociatedGraded.mem_grade_iff.mp y.property
  exact ⟨x, Subtype.ext hx⟩

/-- A free associated graded algebra gives projective graded pieces. -/
theorem projective_gradedPiece [Module.Free (R ⧸ P) P.AssociatedGraded] (n : ℕ) :
    Module.Projective (R ⧸ P) (P.GradedPiece n) := by
  let D := Ideal.AssociatedGraded.grade P
  let i := (D n).subtype ∘ₗ (gradedPieceEquivGrade P n).toLinearMap
  let s : P.AssociatedGraded →ₗ[R ⧸ P] P.GradedPiece n :=
    { toFun := fun x => x n
      map_add' := fun x y => DFinsupp.add_apply x y n
      map_smul' := fun a x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [RingHom.id_apply]
        calc
          ((Ideal.Quotient.mk P a) • x) n = (a • x) n :=
            congrArg (fun y : P.AssociatedGraded => y n)
              (IsScalarTower.algebraMap_smul (R ⧸ P) a x)
          _ = a • x n := DFinsupp.smul_apply a x n
          _ = _ := (Module.IsTorsionBySet.mk_smul (gradedPiece_isTorsionBySet P n) a (x n)).symm }
  apply Module.Projective.of_split i s
  apply LinearMap.ext
  intro x
  exact DirectSum.of_eq_same n x

/-- The degree-zero summand of the associated graded algebra is generated
as a module by the unit. -/
theorem finite_gradeZero : Module.Finite (R ⧸ P) (Ideal.AssociatedGraded.grade P 0) := by
  let e : P.GradedPiece 0 ≃ₗ[R ⧸ P] R ⧸ P :=
    { (Ideal.gradedPieceZeroEquiv P).toAddEquiv with
      map_smul' := fun a x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact (Ideal.gradedPieceZeroEquiv P).map_smul a x }
  let f := e.symm.trans (gradedPieceEquivGrade P 0)
  exact Module.Finite.of_surjective f.toLinearMap f.surjective

/-- Every graded piece is finite when the associated graded algebra is finite
type over its coefficient ring. -/
theorem finite_gradedPiece [Algebra.FiniteType (R ⧸ P) P.AssociatedGraded] (n : ℕ) :
    Module.Finite (R ⧸ P) (P.GradedPiece n) := by
  let D := Ideal.AssociatedGraded.grade P
  let : Module.Finite (R ⧸ P) (D 0) := finite_gradeZero P
  let : IsScalarTower (R ⧸ P) (D 0) P.AssociatedGraded := IsScalarTower.of_algebraMap_eq' (R := R ⧸ P) (S := D 0) (A := P.AssociatedGraded) rfl
  let : Algebra.FiniteType (D 0) P.AssociatedGraded :=
    Algebra.FiniteType.of_restrictScalars_finiteType (R ⧸ P) (D 0) P.AssociatedGraded
  let : Module.Finite (R ⧸ P) (D n) := TauCeti.GradedAlgebra.moduleFinite_gradedPiece_of_finiteType
    (A := R ⧸ P) (B := P.AssociatedGraded) D n
  exact Module.Finite.of_surjective (gradedPieceEquivGrade P n).symm.toLinearMap
    (gradedPieceEquivGrade P n).symm.surjective

end Coefficients

section Rank

open scoped AdicLayers

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (P : Ideal R)

local instance : Algebra (R ⧸ P) (S ⧸ P.map (algebraMap R S)) := localizedQuotientAlgebra P

include M in
/-- Finite free adic layers have the same rank after localizing the coefficient ring. -/
theorem finrank_localizedGradedPiece (n : ℕ) [Nontrivial (R ⧸ P)] [Module.Free (R ⧸ P) (P.GradedPiece n)]
    [Nontrivial (S ⧸ P.map (algebraMap R S))] :
    Module.finrank (S ⧸ P.map (algebraMap R S)) ((P.map (algebraMap R S)).GradedPiece n) =
      Module.finrank (R ⧸ P) (P.GradedPiece n) := by
  let Q := P.map (algebraMap R S)
  let U := R ⧸ P
  let V := S ⧸ Q
  let H := Q.GradedPiece n
  let : Module U H := Module.compHom H (algebraMap U V)
  let : IsScalarTower U V H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R U H := IsScalarTower.of_algebraMap_smul fun a x => by
    change (algebraMap S V (algebraMap R S a)) • x = a • x
    exact (IsScalarTower.algebraMap_smul V (algebraMap R S a) x).trans
      (IsScalarTower.algebraMap_smul S a x)
  let f := localizedGradedPieceMap (S := S) P n
  let g : P.GradedPiece n →ₗ[U] H :=
    { f.toAddHom with
      map_smul' := fun a x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact (f.map_smul a x).trans (IsScalarTower.algebraMap_smul U a (f x)).symm }
  have hg : IsLocalizedModule (M.map (Ideal.Quotient.mk P)) g := by
    change IsLocalizedModule (Algebra.algebraMapSubmonoid U M) g
    apply (IsLocalizedModule.restrictScalars_iff M g).mpr
    exact isLocalizedModule_gradedPieceMap (S := S) M P n
  let : IsLocalization (M.map (Ideal.Quotient.mk P)) V :=
    isLocalization_localizedQuotient (S := S) M P
  let : IsLocalizedModule (M.map (Ideal.Quotient.mk P)) g := hg
  rw [← (IsLocalizedModule.isBaseChange (M.map (Ideal.Quotient.mk P)) V g).equiv.finrank_eq,
    Module.finrank_baseChange]

end Rank

end DartLean.J2JapaneseSemiNoetherian

end
