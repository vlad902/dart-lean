module

public import DartLean.Slop.Valuation.RankOneComplete
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# Finiteness of integral closures: dense and Frobenius descent

* `finite_integralClosure_of_dense` — separable extensions, via a dense embedding into a field all
  of
  whose finite extensions are defectless.
* `finite_integralClosure_of_frobenius` — from separable to all finite extensions for a
  Frobenius-finite valuation ring.
-/

/-!
## Separable local–global descent

Let `O` be a domain with fraction field `F`, and let `F → N` be a field map into a field
with a valuation subring `Ô` such that `Ô ∩ F = O` and `F` is `ϖ`-adically dense in `N` for some
nonunit `ϖ ≠ 0` of `Ô`.  If every finite extension of `N` is defectless over `Ô`, then the integral
closure of `O` in every finite **separable** extension `L/F` is a finite `O`-module
(`finite_integralClosure_of_dense`).

Proof (reorganized so that neither residue fields nor the dimension criterion are needed):
`A = N ⊗_F L` is reduced (separability), hence a finite product of finite field extensions of `N`,
so the integral closure `T` of `Ô` in `A` is `Ô`-finite (`finite_integralClosure_of_isReduced`),
hence free of rank `[L : F]`.  Approximating an `Ô`-basis of `T` by elements `sᵢ ∈ L` (density),
Nakayama shows that the `sᵢ` generate `T`; they form an `F`-basis of `L`, and comparing
coordinates shows that the integral closure of `O` in `L` is exactly `⊕ O sᵢ = L ∩ T`.
-/

universe u

namespace DartLean

section

open TensorProduct Polynomial

section Pi

variable {N : Type u} [Field N] (Ô : ValuationSubring N)

/-- Unbundled form of `IsDefectless`: finitely many integral generators of the integral closure. -/
theorem exists_fin_of_isDefectless (E : Type u) [Field E] [Algebra N E] (h : IsDefectless Ô E) :
    ∃ (n : ℕ) (g : Fin n → E), (∀ i, ((algebraMap N E).comp (algebraMap Ô N)).IsIntegralElem (g i)) ∧
      ∀ y : E, ((algebraMap N E).comp (algebraMap Ô N)).IsIntegralElem y →
        ∃ c : Fin n → Ô, y = ∑ i, algebraMap N E (c i) * g i := by
  let _ : Algebra Ô E := ((algebraMap N E).comp (algebraMap Ô N)).toAlgebra
  have h' : Module.Finite Ô (integralClosure Ô E) := h
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Ô) (M := integralClosure Ô E)
  refine ⟨n, fun i => (s i : E), fun i => (s i).property, fun y hy => ?_⟩
  have hmem : (⟨y, hy⟩ : integralClosure Ô E) ∈ Submodule.span Ô (Set.range s) := hs ▸ trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ô).1 hmem
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this]
  rfl

/-- **Integral closure in a reduced finite algebra.**  If every finite field extension of `N` is
defectless over `Ô`, then the integral closure of `Ô` in any reduced finite `N`-algebra `A` is a
finite `Ô`-module (`A ≅ ∏ A/𝔪` is a finite product of finite field extensions). -/
theorem finite_integralClosure_of_isReduced (A : Type u) [CommRing A] [Algebra N A]
    [Algebra Ô A] [IsScalarTower Ô N A] [Module.Finite N A] [IsReduced A]
    (hfin : ∀ (E : Type u) [Field E] [Algebra N E] [FiniteDimensional N E], IsDefectless Ô E) :
    Module.Finite Ô (integralClosure Ô A) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite N A
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let π : ∀ I : MaximalSpectrum A, A →+* A ⧸ I.asIdeal := fun I => Ideal.Quotient.mk I.asIdeal
  let φ : ∀ I : MaximalSpectrum A, Ô →+* A ⧸ I.asIdeal := fun I =>
    (algebraMap N (A ⧸ I.asIdeal)).comp (algebraMap Ô N)
  have hφ : ∀ I, (π I).comp (algebraMap Ô A) = φ I := fun I => RingHom.ext fun x => by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply Ô N A]; rfl
  let e := IsArtinianRing.equivPi A
  have he : ∀ x I, e x I = π I x := fun _ _ => rfl
  have hinj : ∀ x : A, (∀ I, π I x = 0) → x = 0 := by
    intro x hx
    apply e.injective
    rw [map_zero]
    funext I
    rw [he]; exact hx I
  have hcomp : ∀ x : A, (∀ I, (φ I).IsIntegralElem (π I x)) → IsIntegral Ô x := by
    intro x hx
    choose p hpm hp using hx
    refine ⟨∏ I, p I, monic_prod_of_monic _ _ fun I _ => hpm I, hinj _ fun I => ?_⟩
    rw [Polynomial.hom_eval₂, hφ, Polynomial.eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_univ I) (hp I)
  have hproj : ∀ x : A, IsIntegral Ô x → ∀ I, (φ I).IsIntegralElem (π I x) := by
    rintro x ⟨p, hpm, hp⟩ I
    refine ⟨p, hpm, ?_⟩
    rw [← hφ, ← Polynomial.hom_eval₂, hp, map_zero]
  have hgen : ∀ I : MaximalSpectrum A, ∃ (n : ℕ) (g : Fin n → A ⧸ I.asIdeal),
      (∀ i, (φ I).IsIntegralElem (g i)) ∧
      ∀ y, (φ I).IsIntegralElem y → ∃ c : Fin n → Ô, y = ∑ i, φ I (c i) * g i := by
    intro I
    have : I.asIdeal.IsMaximal := I.isMaximal
    let _ := Ideal.Quotient.field I.asIdeal
    exact exists_fin_of_isDefectless Ô (A ⧸ I.asIdeal) (hfin _)
  choose n g hgint hgspan using hgen
  let h : (Σ I : MaximalSpectrum A, Fin (n I)) → A := fun p => e.symm (Pi.single p.1 (g p.1 p.2))
  have hπh : ∀ p J, π J (h p) = Pi.single (M := fun I : MaximalSpectrum A => A ⧸ I.asIdeal)
      p.1 (g p.1 p.2) J := by
    intro p J
    rw [← he]
    simp [h]
  have hhint : ∀ p, IsIntegral Ô (h p) := by
    intro p
    apply hcomp
    intro J
    rw [hπh]
    by_cases hJ : J = p.1
    · subst hJ
      rw [Pi.single_eq_same]
      exact hgint _ _
    · rw [Pi.single_eq_of_ne hJ]
      exact RingHom.isIntegralElem_zero _
  let hT : (Σ I : MaximalSpectrum A, Fin (n I)) → integralClosure Ô A := fun p => ⟨h p, hhint p⟩
  refine ⟨⟨Finset.univ.image hT, ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  rintro ⟨t, ht⟩ -
  choose c hc using fun I => hgspan I (π I t) (hproj t ht I)
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun p => c p.1 p.2, Subtype.ext ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hT]
  symm
  rw [← sub_eq_zero]
  apply hinj
  intro J
  rw [map_sub, map_sum, hc J, Fintype.sum_sigma, sub_eq_zero]
  rw [Finset.sum_eq_single J]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, hπh, Pi.single_eq_same, ← RingHom.comp_apply, hφ]
  · intro I _ hI
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Algebra.smul_def, map_mul, hπh]
    rw [Pi.single_eq_of_ne (Ne.symm hI), mul_zero]
  · intro h; exact absurd (Finset.mem_univ J) h

end Pi

section Descent

variable {O : Type u} [CommRing O] [IsDomain O]
  {F : Type u} [Field F] [Algebra O F] [IsFractionRing O F]
  {N : Type u} [Field N] [Algebra F N] (Ô : ValuationSubring N) (ϖ : N)

/-- **Separable local–global descent.**  Let `F = Frac O` (`O` any domain) map
into a field `N` with valuation subring `Ô` such that `Ô ∩ F = O`, and such that `F` is dense in
`N` modulo `ϖ Ô` for a nonzero nonunit `ϖ ∈ Ô`.  If every finite extension of `N` is defectless,
then the integral closure of `O` in a finite separable `L/F` is `O`-finite. -/
theorem finite_integralClosure_of_dense
    (hO : ∀ a : O, algebraMap F N (algebraMap O F a) ∈ Ô)
    (hcomap : ∀ f : F, algebraMap F N f ∈ Ô → ∃ a : O, algebraMap O F a = f)
    (hϖ : ϖ ∈ Ô) (hϖ1 : ϖ⁻¹ ∉ Ô)
    (hdense : ∀ c : N, ∃ f : F, ∃ d ∈ Ô, c - algebraMap F N f = ϖ * d)
    (hfin : ∀ (E : Type u) [Field E] [Algebra N E] [FiniteDimensional N E], IsDefectless Ô E)
    (L : Type u) [Field L] [Algebra F L] [Algebra O L] [IsScalarTower O F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    Module.Finite O (integralClosure O L) := by
  classical
  let ψ : O →+* Ô := ((algebraMap F N).comp (algebraMap O F)).codRestrict Ô hO
  let A := N ⊗[F] L
  have hred : IsReduced A := by
    have : Algebra.FormallyUnramified F L := Algebra.FormallyUnramified.of_isSeparable F L
    exact Algebra.FormallyUnramified.isReduced_of_field N A
  have hTfin : Module.Finite Ô (integralClosure Ô A) :=
    finite_integralClosure_of_isReduced Ô A hfin
  set T := integralClosure Ô A with hTdef
  let j : L →ₐ[F] A := Algebra.TensorProduct.includeRight
  have hjO : ∀ a : O, j (algebraMap O L a) = algebraMap Ô A (ψ a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply O F L, AlgHom.commutes,
      IsScalarTower.algebraMap_apply F N A, IsScalarTower.algebraMap_apply Ô N A]
    rfl
  have hint : ∀ l : L, IsIntegral O l → j l ∈ T := by
    rintro l ⟨p, hpm, hp⟩
    refine ⟨p.map ψ, hpm.map ψ, ?_⟩
    have hc : (algebraMap Ô A).comp ψ = (j : L →+* A).comp (algebraMap O L) :=
      RingHom.ext fun a => (hjO a).symm
    rw [eval₂_map, hc, show j l = (j : L →+* A) l from rfl, ← Polynomial.hom_eval₂, hp,
      map_zero]
  have hsm : ∀ (r : Ô) (x : A), r • x = (r : N) • x := fun r x => by
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply Ô N A]; rfl
  -- `T` is free over `Ô`
  have hflat : Module.Flat Ô T := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).1 hx
    have ha0 : (a : N) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero ha (Subtype.ext h0)
    have hu : IsUnit (algebraMap Ô A a) := by
      rw [IsScalarTower.algebraMap_apply Ô N A]
      exact (isUnit_iff_ne_zero.2 ha0).map (algebraMap N A)
    have h2 : algebraMap Ô A a * (x : A) = 0 := by
      rw [← Algebra.smul_def]; exact congrArg Subtype.val hax
    exact Subtype.ext (by simpa using hu.mul_right_eq_zero.1 h2)
  have : Module.Free Ô T := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis Ô T
  -- an integral `F`-basis of `L`
  let B0 := Module.finBasis F L
  obtain ⟨y, hy0, hyint⟩ := exists_integral_multiples O F (Finset.univ.image B0)
  have hyF : algebraMap O F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).2 hy0
  let B := B0.isUnitSMul (w := fun _ => algebraMap O F y) fun _ => isUnit_iff_ne_zero.2 hyF
  have hB : ∀ k, IsIntegral O (B k) := by
    intro k
    have := hyint (B0 k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    rw [Module.Basis.isUnitSMul_apply, algebraMap_smul]
    exact this
  let BA := Algebra.TensorProduct.basis N B
  have hBA : ∀ k, BA k = j (B k) := fun k => by rw [Algebra.TensorProduct.basis_apply]; rfl
  have hBT : ∀ k, BA k ∈ T := fun k => hBA k ▸ hint _ (hB k)
  let bA := fun i => ((b i : T) : A)
  have hbT : ∀ i, bA i ∈ T := fun i => (b i).property
  have hspanT : ∀ t ∈ T, t ∈ Submodule.span N (Set.range bA) := by
    intro t ht
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ô).1 (b.mem_span (⟨t, ht⟩ : T))
    have := congrArg Subtype.val hc
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => by
      rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hbtop : ⊤ ≤ Submodule.span N (Set.range bA) := by
    rw [← BA.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hspanT _ (hBT k)
  have hli : LinearIndependent N bA := by
    have h1 : LinearIndependent Ô bA :=
      b.linearIndependent.map' (Subalgebra.toSubmodule T).subtype (Submodule.ker_subtype _)
    exact (LinearIndependent.iff_fractionRing Ô N).1 h1
  have hrank : Fintype.card (Module.Free.ChooseBasisIndex Ô T) = Module.finrank N A :=
    (Module.finrank_eq_card_basis (Module.Basis.mk hli hbtop)).symm
  -- approximation of the basis `b` by elements of `L`
  have happrox : ∀ i, ∃ s : L, ∃ w ∈ T, bA i - j s = ϖ • w := by
    intro i
    choose f d hd hfd using fun k => hdense (BA.repr (bA i) k)
    refine ⟨∑ k, f k • B k, ∑ k, d k • BA k, ?_, ?_⟩
    · refine T.sum_mem fun k _ => ?_
      have h1 := T.smul_mem (hBT k) (⟨d k, hd k⟩ : Ô)
      rwa [hsm] at h1
    · rw [map_sum, Finset.smul_sum]
      conv_lhs => rw [← BA.sum_repr (bA i)]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, ← hBA, ← algebraMap_smul N (f k), ← sub_smul, hfd k, mul_smul]
  choose s w hwT hsw using happrox
  have hsT : ∀ i, j (s i) ∈ T := fun i => by
    have e1 : j (s i) = bA i - ϖ • w i := by rw [← hsw]; abel
    rw [e1]
    refine T.sub_mem (hbT i) ?_
    have h1 := T.smul_mem (hwT i) (⟨ϖ, hϖ⟩ : Ô)
    rwa [hsm] at h1
  let ϖ' : Ô := ⟨ϖ, hϖ⟩
  have hϖm : ϖ' ∈ IsLocalRing.maximalIdeal Ô := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hϖ1 (inv_mem_of_isUnit Ô hu)
  let sT : _ → T := fun i => ⟨j (s i), hsT i⟩
  have hgen : ⊤ ≤ Submodule.span Ô (Set.range sT) := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {ϖ'})
      Module.Finite.fg_top ?_ ?_
    · rw [IsLocalRing.ringJacobson_eq_maximalIdeal _, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hϖm
    · have hb : ∀ i, b i ∈ Submodule.span Ô (Set.range sT) ⊔ Ideal.span {ϖ'} • ⊤ := by
        intro i
        have e1 : b i = sT i + ϖ' • (⟨w i, hwT i⟩ : T) := by
          apply Subtype.ext
          rw [Subalgebra.coe_add, SetLike.val_smul, hsm]
          change bA i = j (s i) + ϖ • w i
          rw [← hsw]; abel
        rw [e1]
        exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
      intro t _
      exact (Submodule.span_le.2 (Set.range_subset_iff.2 hb)) (b.mem_span t)
  have hmemT : ∀ t : T, ∃ c : _ → Ô, ∑ i, (c i : N) • j (s i) = t := by
    intro t
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ô).1 (hgen Submodule.mem_top)
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val (hc.trans (rfl : t = t))
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hsm] at this
    exact this
  have hsN : ⊤ ≤ Submodule.span N (Set.range fun i => j (s i)) := by
    refine hbtop.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := hmemT (b i)
    rw [show bA i = ((b i : T) : A) from rfl, ← hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsli : LinearIndependent N fun i => j (s i) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsN hrank
  have hsF : LinearIndependent F s := by
    rw [Fintype.linearIndependent_iff] at hsli ⊢
    intro g hg i
    have := hsli (fun i => algebraMap F N (g i)) (by
      have := congrArg j hg
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, algebraMap_smul])
    exact (algebraMap F N).injective (by rw [this i, map_zero])
  have hcardL : Fintype.card (Module.Free.ChooseBasisIndex Ô T) = Module.finrank F L :=
    hrank.trans Module.finrank_baseChange
  have : Nonempty (Module.Free.ChooseBasisIndex Ô T) := by
    rw [← Fintype.card_pos_iff, hcardL]; exact Module.finrank_pos
  let Bs := basisOfLinearIndependentOfCardEqFinrank hsF hcardL
  have hBs : ∀ i, Bs i = s i := fun i => by simp [Bs]
  -- the integral closure is `⊕ O sᵢ`
  have hA : ∀ l : L, j l ∈ T → l ∈ Submodule.span O (Set.range s) := by
    intro l hl
    obtain ⟨c, hc⟩ := hmemT ⟨j l, hl⟩
    have hl' : j l = ∑ i, algebraMap F N (Bs.repr l i) • j (s i) := by
      conv_lhs => rw [← Bs.sum_repr l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hBs, algebraMap_smul]
    have heq : ∀ i, algebraMap F N (Bs.repr l i) = c i := by
      have := (Fintype.linearIndependent_iff.1 hsli) (fun i => algebraMap F N (Bs.repr l i) - c i)
        (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hl', hc, sub_self])
      exact fun i => sub_eq_zero.1 (this i)
    choose a ha using fun i => hcomap _ ((heq i).symm ▸ (c i).property)
    rw [← Bs.sum_repr l]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← ha i, algebraMap_smul, hBs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let R' : Submodule O L :=
    { carrier := {l | j l ∈ T}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact T.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact T.zero_mem
      smul_mem' := fun a l hl => by
        simp only [Set.mem_ofPred_eq] at hl ⊢
        rw [Algebra.smul_def, map_mul, hjO]
        exact T.mul_mem (T.algebraMap_mem _) hl }
  have hC : Submodule.span O (Set.range s) ≤ R' :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hsT)
  have hR'int : ∀ l ∈ R', IsIntegral O l := by
    intro l hl
    refine isIntegral_of_smul_mem_submodule (Submodule.span O (Set.range s)) ?_
      (Submodule.fg_span (Set.finite_range s)) l ?_
    · intro h0
      obtain ⟨i⟩ := ‹Nonempty (Module.Free.ChooseBasisIndex Ô T)›
      have : s i ∈ (⊥ : Submodule O L) := h0 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Bs.ne_zero i (by rw [hBs]; exact (Submodule.mem_bot O).1 this)
    · intro n hn
      apply hA
      rw [smul_eq_mul, map_mul]
      exact T.mul_mem hl (hC hn)
  have heq : (integralClosure O L).toSubmodule = Submodule.span O (Set.range s) := by
    apply le_antisymm
    · intro l hl; exact hA l (hint l hl)
    · intro l hl; exact hR'int l (hC hl)
  exact (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (integralClosure O L))).2
    (heq ▸ Submodule.fg_span (Set.finite_range s))

end Descent

end

/-!
## Purely inseparable reduction

Let `O` be a valuation ring with fraction field `F` of exponential characteristic `p`, which is
*Frobenius-finite*: for every `e`, `O` is a finitely generated module over its subring of
`pᵉ`-th powers (`hfrob`; for `O = V(x)` with `V` perfect, generated by `1, x, …, x^{pᵉ-1}`).  If the
integral closure of `O` in every finite **separable** extension of `F` is `O`-finite, then the same
holds for every finite extension `L/F` (`finite_integralClosure_of_frobenius`).

Proof (avoiding the route through `L = L_s(x^{1/q})`): let `L_s` be the
separable closure of `F` in `L` and `q = pᵉ` with `L^q ⊆ L_s`.  The Frobenius `l ↦ l^q` embeds `L`
into `L_s`, semilinearly for `a ↦ a^q` on `O`.  Twisting the `O`-algebra structure of `L_s` by the
Frobenius of `O` (`FrobTwist`), the integral closure of `O` in `L_s` is unchanged as a set
(`expand`/`map` of monic polynomials) and stays `O`-finite by Frobenius-finiteness, and `L` becomes
an `O`-subextension of it; the subextension lemma `module_finite_integralClosure_of_subfield`
concludes.
-/

open Polynomial

/-- A type synonym of a field, used to equip it with a Frobenius-twisted algebra structure. -/
def FrobTwist (E : Type u) : Type u := E

instance (E : Type u) [h : Field E] : Field (FrobTwist E) := h

/-- **Purely inseparable reduction.** -/
theorem finite_integralClosure_of_frobenius
    {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
    {F : Type u} [Field F] [Algebra O F] [IsFractionRing O F]
    (hfrob : ∀ e : ℕ, ∃ (n : ℕ) (x : Fin n → O), ∀ a : O, ∃ c : Fin n → O,
      a = ∑ i, c i ^ ringExpChar F ^ e * x i)
    (hsep : ∀ (L : Type u) [Field L] [Algebra F L] [Algebra O L] [IsScalarTower O F L]
      [FiniteDimensional F L] [Algebra.IsSeparable F L], Module.Finite O (integralClosure O L))
    (L : Type u) [Field L] [Algebra F L] [Algebra O L] [IsScalarTower O F L]
    [FiniteDimensional F L] :
    Module.Finite O (integralClosure O L) := by
  classical
  set p := ringExpChar F
  have : ExpChar F p := ringExpChar.expChar F
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap F L).injective p
  have : ExpChar O p := (algebraMap O F).expChar (IsFractionRing.injective O F) p
  let Ls := separableClosure F L
  have : ExpChar Ls p := expChar_of_injective_algebraMap (algebraMap F Ls).injective p
  have hS : Module.Finite O (integralClosure O Ls) := hsep Ls
  -- a uniform exponent for the purely inseparable extension `L / L_s`
  obtain ⟨e, he⟩ : ∃ e, ∀ l : L, l ^ p ^ e ∈ Ls := by
    have := separableClosure.isPurelyInseparable F L
    let bL := Module.finBasis Ls L
    choose nb hnb using fun i => IsPurelyInseparable.pow_mem Ls p (bL i)
    refine ⟨∑ i, nb i, fun l => ?_⟩
    have hpow : ∀ (y : L) (k m : ℕ), k ≤ m → y ^ p ^ k ∈ Ls → y ^ p ^ m ∈ Ls := by
      intro y k m hkm hy
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      rw [pow_add, pow_mul]
      exact pow_mem hy _
    rw [← bL.sum_repr l, ← iterateFrobenius_def, map_sum]
    refine sum_mem fun i _ => ?_
    rw [iterateFrobenius_def, Algebra.smul_def, mul_pow]
    refine mul_mem (pow_mem ?_ _) (hpow _ _ _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) ?_)
    · rw [IntermediateField.algebraMap_apply]; exact (bL.repr l i).property
    · obtain ⟨y, hy⟩ := hnb i
      rw [← hy, IntermediateField.algebraMap_apply]
      exact y.property
  have hq : 0 < p ^ e := pow_pos (expChar_pos F p) e
  let frobO := iterateFrobenius O p e
  let frobLs := iterateFrobenius Ls p e
  let ρ : O →+* Ls := (algebraMap O Ls).comp frobO
  have hρ : frobLs.comp (algebraMap O Ls) = ρ := RingHom.ext fun a => by
    simp [ρ, frobO, frobLs, iterateFrobenius_def, map_pow]
  let E' := FrobTwist Ls
  let toT : Ls → E' := id
  let _ : Algebra O E' := (show O →+* E' from ρ).toAlgebra
  let ψ : L →+* E' := show L →+* Ls from (iterateFrobenius L p e).codRestrict Ls fun l => by
    rw [iterateFrobenius_def]; exact he l
  let _ : Algebra L E' := ψ.toAlgebra
  have : IsScalarTower O L E' := IsScalarTower.of_algebraMap_eq fun a => by
    apply Subtype.ext
    change ((algebraMap O Ls (frobO a) : Ls) : L) = (algebraMap O L a) ^ p ^ e
    simp only [frobO, iterateFrobenius_def]
    rw [← map_pow, IsScalarTower.algebraMap_apply O F Ls, IsScalarTower.algebraMap_apply O F L]
    rfl
  -- integrality is the same for both structures
  have key1 : ∀ z : Ls, IsIntegral O z → IsIntegral O (toT z) := by
    rintro z ⟨P, hPm, hP⟩
    refine ⟨expand O (p ^ e) P, hPm.expand hq, ?_⟩
    rw [← aeval_def, expand_aeval, aeval_def]
    change eval₂ ρ (z ^ p ^ e) P = 0
    rw [← hρ, ← iterateFrobenius_def, ← Polynomial.hom_eval₂, hP, map_zero]
  have key2 : ∀ z : E', IsIntegral O z → IsIntegral O (show Ls from z) := by
    rintro z ⟨P, hPm, hP⟩
    exact ⟨P.map frobO, hPm.map _, by rw [eval₂_map]; exact hP⟩
  have hfinT : Module.Finite O (integralClosure O E') := by
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := O) (M := integralClosure O Ls)
    obtain ⟨n, x, hx⟩ := hfrob e
    let G : Fin n × Fin m → integralClosure O E' := fun ij =>
      ⟨toT (algebraMap O Ls (x ij.1) * g ij.2),
        key1 _ ((isIntegral_algebraMap (R := O) (A := Ls)).mul (g ij.2).property)⟩
    refine ⟨⟨Finset.univ.image G, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    rintro y -
    have hy : (⟨show Ls from (y : E'), key2 _ y.property⟩ : integralClosure O Ls) ∈
        Submodule.span O (Set.range g) := hg ▸ trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hy
    choose c hc using fun j => hx (a j)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ij => c ij.2 ij.1, Subtype.ext ?_⟩
    have ha' := congrArg Subtype.val ha
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at ha'
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, G]
    change _ = show Ls from (y : E')
    rw [← ha', Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hc j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ρ (c j i) * (algebraMap O Ls (x i) * g j) = _
    simp only [ρ, frobO, RingHom.comp_apply, iterateFrobenius_def, map_mul, map_pow]
    ring
  have hinj : Function.Injective (algebraMap O L) := by
    rw [IsScalarTower.algebraMap_eq O F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective O F)
  exact module_finite_integralClosure_of_subfield (O := O) (E := L) (E' := E') hinj

end DartLean
