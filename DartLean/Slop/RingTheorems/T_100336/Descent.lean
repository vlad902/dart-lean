module

public import Mathlib.RingTheory.Finiteness.Nakayama

public import DartLean.Slop.Valuation.RaynaudGruson
public import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

/-!
# Lyu's Corollaries 25 and 27: descent of N-1/N-2

Source: S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, Lemma 17, Corollary 25, Corollary 27 (§2.1, §2.4).
The helpers (kernel argument, retractions, descent along a union) come first; the exported
statements are at the end of the file.
-/

/-!
## Integral closure as a kernel (Lyu Corollary 25 core)

For a Prüfer domain `D` and `P = D[x₁,…,xₙ]`: if a field `L` over `P` (with `D ↪ L`) embeds into a
field `Ω`, and some finitely generated `P`-submodule `N ⊆ Ω` of `P`-integral elements contains the
image of every `P`-integral element of `L`, then the integral closure of `P` in `L` is a finite
`P`-module.  Indeed it is `N ∩ L`, the kernel of `N → Ω ⧸ L`, and `Ω ⧸ L` is `D`-torsion-free,
so `fg_ker_of_forall_smul_eq_zero` (coherence over Prüfer `D`) applies.
-/

universe u

namespace DartLean

namespace T100336

open MvPolynomial

/-- The integral closure of `P = D[x₁,…,xₙ]` (`D` Prüfer) in a field `L` is finite over `P` as soon
as it embeds into a finitely generated `P`-module `N` of integral elements of a larger field `Ω`. -/
theorem finite_integralClosure_of_le_fg {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (n : ℕ) {L Ω : Type u} [Field L] [Field Ω] [Algebra (MvPolynomial (Fin n) D) L]
    [Algebra (MvPolynomial (Fin n) D) Ω] (ι : L →+* Ω)
    (hι : ∀ p, ι (algebraMap (MvPolynomial (Fin n) D) L p) = algebraMap _ Ω p)
    (hD : ∀ d : D, d ≠ 0 → algebraMap (MvPolynomial (Fin n) D) L (C d) ≠ 0)
    (N : Submodule (MvPolynomial (Fin n) D) Ω) (hN : N.FG)
    (hNint : ∀ y ∈ N, IsIntegral (MvPolynomial (Fin n) D) y)
    (hle : ∀ z : L, IsIntegral (MvPolynomial (Fin n) D) z → ι z ∈ N) :
    Module.Finite (MvPolynomial (Fin n) D) (integralClosure (MvPolynomial (Fin n) D) L) := by
  set P := MvPolynomial (Fin n) D
  let ιₐ : L →ₐ[P] Ω := { ι with commutes' := hι }
  let W : Submodule P Ω := LinearMap.range ιₐ.toLinearMap
  have : Module.Finite P N := Module.Finite.iff_fg.mpr hN
  let f : N →ₗ[P] Ω ⧸ W := W.mkQ ∘ₗ N.subtype
  have htf : ∀ d : D, d ≠ 0 → ∀ x : Ω ⧸ W, (C d : P) • x = 0 → x = 0 := by
    intro d hd x hx
    obtain ⟨x, rfl⟩ := W.mkQ_surjective x
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨l, hl⟩ := hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨l / algebraMap P L (C d), ?_⟩
    change ι (l / algebraMap P L (C d)) = x
    have hl' : ι l = algebraMap P Ω (C d) * x := by
      rw [← Algebra.smul_def]; exact hl
    have h0 : algebraMap P Ω (C d) ≠ 0 := by
      rw [← hι]; exact (map_ne_zero ι).mpr (hD d hd)
    rw [map_div₀, hl', hι, mul_div_cancel_left₀ _ h0]
  have hker := fg_ker_of_forall_smul_eq_zero hpr n htf f
  have hmap : (integralClosure P L).toSubmodule.map ιₐ.toLinearMap =
      (LinearMap.ker f).map N.subtype := by
    ext y
    simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, mem_integralClosure_iff,
      LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.subtype_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨ιₐ z, hle z hz⟩, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyN⟩, ⟨z, hz⟩, rfl⟩
      refine ⟨z, ?_, hz⟩
      have hzi : IsIntegral P (ιₐ z) := by
        change IsIntegral P (ιₐ.toLinearMap z); rw [hz]; exact hNint y hyN
      exact (isIntegral_algHom_iff ιₐ ι.injective).mp hzi
  have hfg : ((integralClosure P L).toSubmodule.map ιₐ.toLinearMap).FG := by
    rw [hmap]; exact hker.map _
  exact Module.Finite.iff_fg.mpr (Submodule.fg_of_fg_map_injective _ ι.injective hfg)

end T100336

/-!
## Retractions of finite Prüfer extensions, descent of linear relations

Helpers for Lyu Corollary 27 (below), replacing Lemma 17's faithfully flat
descent (Stacks 03C4, 090N) by an elementary retraction argument.

* `exists_retraction`: if `A ⊆ A'` are subalgebras of a domain `E`, `A` is Prüfer and `A'` is finite,
  then `A → A'` has an `A`-linear retraction (`A'` is finite projective and faithful over `A`, so its
  trace ideal is `A`).
* `exists_eq_sum_mul_of_retraction`: applying such a retraction coefficientwise, a linear relation
  `η = ∑ⱼ gⱼ γⱼ` between polynomials with coefficients in `A`, whose coefficients `gⱼ` lie in `A'[x]`,
  also holds with coefficients in `A[x]`.
* `mem_span_C_of_coeff_mem`, `isIntegral_mvPolynomial_map`: bookkeeping for `D[x] → E[x]`.
-/

namespace T100336

open MvPolynomial

/-- **Retraction of a finite extension of a Prüfer domain.**  If `A ⊆ A'` are subalgebras of a domain
`E`, `A` is Prüfer and `A'` is a finite `D`-module, there is a map `r : E → E` with values in `A`
which restricts to the identity on `A` and to an `A`-linear map on `A'`. -/
theorem exists_retraction {D E : Type u} [CommRing D] [CommRing E] [IsDomain E] [Algebra D E]
    {A A' : Subalgebra D E} (hAA' : A ≤ A') (hA : IsPrufer A) [Module.Finite D A'] :
    ∃ r : E → E, (∀ x, r x ∈ A) ∧ (∀ a ∈ A, r a = a) ∧
      (∀ x ∈ A', ∀ y ∈ A', r (x + y) = r x + r y) ∧
      (∀ a ∈ A, ∀ x ∈ A', r (a * x) = a * r x) := by
  classical
  let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra
  have : IsScalarTower D A A' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite A A' := Module.Finite.of_restrictScalars_finite D A A'
  have hinj : Function.Injective (algebraMap A A') := Subalgebra.inclusion_injective hAA'
  have : Module.IsTorsionFree A A' := Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x hx => by
    rw [Algebra.smul_def, mul_eq_zero] at hx
    exact hx.imp (fun h => hinj (by rw [h, map_zero])) id
  obtain ⟨s, hs⟩ := Module.projective_def.mp (projective_of_isTorsionFree_of_isPrufer hA A')
  let T : Ideal A := Ideal.span (Set.range fun zb : A' × A' => s zb.1 zb.2)
  have hT : T = ⊤ := by
    by_contra hT
    obtain ⟨m, hm, hTm⟩ := Ideal.exists_le_maximal T hT
    have hle : (⊤ : Submodule A A') ≤ m • ⊤ := by
      intro z _
      rw [← hs z, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem_smul (hTm (Ideal.subset_span ⟨(z, b), rfl⟩)) Submodule.mem_top
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
      Module.Finite.fg_top hle
    have hr0 : r = 0 := by
      have := hr 1 Submodule.mem_top
      rw [Algebra.smul_def, mul_one] at this
      exact hinj (by rw [this, map_zero])
    subst hr0
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using m.neg_mem hr1))
  have h1 : (1 : A) ∈ T := hT ▸ Submodule.mem_top
  obtain ⟨k, α, w, hw⟩ := Submodule.mem_span_set'.mp h1
  choose zb hzb using fun i => (w i).property
  let rA : A' →ₗ[A] A := ∑ i, α i • ((FunLike.evalLinearMap A (A' →₀ A) (zb i).2) ∘ₗ s ∘ₗ
    LinearMap.mulLeft A ((zb i).1))
  have hrA : ∀ a : A, rA (algebraMap A A' a) = a := fun a => by
    simp only [rA, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, FunLike.evalLinearMap_apply]
    conv_rhs => rw [← mul_one a, ← hw]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_apply, ← hzb i]
    simp only [smul_eq_mul]; ring
  refine ⟨fun x => if hx : x ∈ A' then ((rA ⟨x, hx⟩ : A) : E) else 0, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    split_ifs
    · exact (rA _).property
    · exact A.zero_mem
  · intro a ha
    simp only [hAA' ha, ↓reduceDIte]
    exact congrArg Subtype.val (hrA ⟨a, ha⟩)
  · intro x hx y hy
    simp only [hx, hy, A'.add_mem hx hy, ↓reduceDIte]
    have : (⟨x + y, A'.add_mem hx hy⟩ : A') = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add]; rfl
  · intro a ha x hx
    simp only [hx, A'.mul_mem (hAA' ha) hx, ↓reduceDIte]
    have : (⟨a * x, A'.mul_mem (hAA' ha) hx⟩ : A') = (⟨a, ha⟩ : A) • ⟨x, hx⟩ := rfl
    rw [this, map_smul]; rfl

private lemma retraction_sum {D E : Type*} [CommRing D] [CommRing E] [Algebra D E]
    {A' : Subalgebra D E} {r : E → E} (hr0 : r 0 = 0)
    (hr3 : ∀ x ∈ A', ∀ y ∈ A', r (x + y) = r x + r y) {κ : Type*} (s : Finset κ) (f : κ → E)
    (hf : ∀ i ∈ s, f i ∈ A') : r (∑ i ∈ s, f i) = ∑ i ∈ s, r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr0]
  | insert i s hi ih =>
    have hf' : ∀ j ∈ s, f j ∈ A' := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hr3 _ (hf i (Finset.mem_insert_self _ _)) _ (A'.sum_mem hf'), ih hf']

/-- **Descent of a linear relation along a retraction.**  If `η k = ∑ⱼ gⱼ * γⱼₖ` with `η`, `γ`
having coefficients in `A` and `g` coefficients in `A' ⊇ A`, and `r` is a retraction as in
`exists_retraction`, then the same relation holds with some `g'` having coefficients in `A`. -/
theorem exists_eq_sum_mul_of_retraction {D E : Type u} [CommRing D] [CommRing E] [Algebra D E]
    {A A' : Subalgebra D E} (hAA' : A ≤ A') (r : E → E) (hr1 : ∀ x, r x ∈ A)
    (hr2 : ∀ a ∈ A, r a = a) (hr3 : ∀ x ∈ A', ∀ y ∈ A', r (x + y) = r x + r y)
    (hr4 : ∀ a ∈ A, ∀ x ∈ A', r (a * x) = a * r x)
    {σ ι J : Type*} [Fintype J] (η : ι → MvPolynomial σ E) (γ : J → ι → MvPolynomial σ E)
    (g : J → MvPolynomial σ E) (hη : ∀ k m, (η k).coeff m ∈ A) (hγ : ∀ j k m, (γ j k).coeff m ∈ A)
    (hg : ∀ j m, (g j).coeff m ∈ A') (h : ∀ k, η k = ∑ j, g j * γ j k) :
    ∃ g' : J → MvPolynomial σ E, (∀ j m, (g' j).coeff m ∈ A) ∧ ∀ k, η k = ∑ j, g' j * γ j k := by
  classical
  have hr0 : r 0 = 0 := hr2 0 A.zero_mem
  let ρ : MvPolynomial σ E → MvPolynomial σ E := fun p =>
    ∑ m ∈ p.support, monomial m (r (p.coeff m))
  have hρ : ∀ p m, (ρ p).coeff m = r (p.coeff m) := fun p m => by
    simp only [ρ, coeff_sum, coeff_monomial, Finset.sum_ite_eq, mem_support_iff]
    split_ifs with hm
    · rfl
    · rw [not_not.mp hm, hr0]
  refine ⟨fun j => ρ (g j), fun j m => by rw [hρ]; exact hr1 _, fun k => ?_⟩
  ext m
  rw [← hr2 _ (hη k m), h k]
  simp only [coeff_sum, coeff_mul]
  rw [retraction_sum hr0 hr3 _ _ (fun j _ => A'.sum_mem fun x _ => A'.mul_mem (hg j _) (hAA' (hγ j k _)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [retraction_sum hr0 hr3 _ _ (fun x _ => A'.mul_mem (hg j _) (hAA' (hγ j k _)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hρ, mul_comm, hr4 _ (hγ j k _) _ (hg j _), mul_comm]

/-- A polynomial over `E` whose coefficients lie in the `D`-span of `S` lies in the
`D[x]`-span of the constants `C s`, `s ∈ S`. -/
theorem mem_span_C_of_coeff_mem {D E σ : Type*} [CommRing D] [CommRing E] [Algebra D E]
    [Algebra (MvPolynomial σ D) (MvPolynomial σ E)]
    (halg : algebraMap (MvPolynomial σ D) (MvPolynomial σ E) = map (algebraMap D E))
    (S : Set E) (p : MvPolynomial σ E) (hp : ∀ m, p.coeff m ∈ Submodule.span D S) :
    p ∈ Submodule.span (MvPolynomial σ D) (C '' S) := by
  have key : ∀ m, ∀ a ∈ Submodule.span D S,
      (monomial m a : MvPolynomial σ E) ∈ Submodule.span (MvPolynomial σ D) (C '' S) := by
    intro m a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      have : monomial m a = (monomial m 1 : MvPolynomial σ D) • (C a : MvPolynomial σ E) := by
        rw [Algebra.smul_def, halg, map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul d a _ ha =>
      have : monomial m (d • a) =
          (C d : MvPolynomial σ D) • (monomial m a : MvPolynomial σ E) := by
        rw [Algebra.smul_def (C d : MvPolynomial σ D), halg, map_C, C_mul_monomial,
          ← Algebra.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ ha
  rw [p.as_sum]
  exact Submodule.sum_mem _ fun m _ => key m _ (hp m)

/-- If `E` is integral over `D`, then `E[x]` is integral over `D[x]`. -/
theorem isIntegral_mvPolynomial_map {D E σ : Type*} [CommRing D] [CommRing E] [Algebra D E]
    [Algebra (MvPolynomial σ D) (MvPolynomial σ E)]
    (halg : algebraMap (MvPolynomial σ D) (MvPolynomial σ E) = map (algebraMap D E))
    [Algebra.IsIntegral D E] : Algebra.IsIntegral (MvPolynomial σ D) (MvPolynomial σ E) := by
  refine ⟨fun p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine IsIntegral.map_of_comp_eq (C : D →+* MvPolynomial σ D) (C : E →+* MvPolynomial σ E) ?_
      (Algebra.IsIntegral.isIntegral a)
    ext x; simp [halg]
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp =>
    refine hp.mul ?_
    have : (X i : MvPolynomial σ E) = algebraMap (MvPolynomial σ D) _ (X i) := by
      rw [halg, map_X]
    rw [this]
    exact isIntegral_algebraMap

/-- A polynomial over `E` lies in the image of `A[x]` iff all its coefficients lie in `A`. -/
theorem mem_range_map_val_iff {D E σ : Type*} [CommRing D] [CommRing E] [Algebra D E]
    {A : Subalgebra D E} {p : MvPolynomial σ E} :
    p ∈ (map (A.val : A →+* E)).range ↔ ∀ m, p.coeff m ∈ A := by
  classical
  rw [RingHom.mem_range, ← Set.mem_range, mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : p.coeff m = 0
    · rw [hm]; exact A.zero_mem
    · obtain ⟨a, ha⟩ := h (coeff_mem_coeffs m hm)
      rw [← ha]; exact a.property
  · intro h x hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨_, h m⟩, rfl⟩

end T100336

/-!
## Descent of integral closures along a union of finite Prüfer extensions

The linear-algebra core of Lyu Corollary 27.  Setting: `D ⊆ E`, every
finite subset of `E` lies in a finite Prüfer `D`-subalgebra, `P = D[x]`, `P_E = E[x]`, and `L'` a
finite extension of `K' = Frac(E[x])` with a `K'`-basis `e`.  After clearing denominators
(`σ v = ∑ β e`, all coefficients of `σ, β` in a finite Prüfer `A ⊆ E`), an `E[x]`-linear
combination `y = ∑ fⱼ gⱼ` of the generators `gⱼ`, with `y` also a `P`-combination of the `w`'s up
to a denominator, is already an `A[x]`-combination (`exists_eq_sum_of_descent`), via the retraction
`exists_retraction` of a larger finite Prüfer `A' ⊇ A` onto `A`.
-/

namespace T100336

open MvPolynomial

variable {D E : Type u} [CommRing D] [CommRing E] [IsDomain E] [Algebra D E] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E)]

/-- **Descent of the coefficients of an integral element** (core of Lyu Corollary 27). -/
theorem exists_eq_sum_of_descent
    (halg : algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) = map (algebraMap D E))
    (hdir : ∀ s : Finset E, ∃ A : Subalgebra D E, (s : Set E) ⊆ A ∧ Module.Finite D A ∧
      IsPrufer A)
    {K' L' : Type u} [Field K'] [Field L'] [Algebra (MvPolynomial (Fin n) E) K']
    [Algebra (MvPolynomial (Fin n) E) L'] [Algebra K' L'] [IsScalarTower (MvPolynomial (Fin n) E) K' L']
    [Algebra (MvPolynomial (Fin n) D) L']
    [IsScalarTower (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) L']
    (hK' : Function.Injective (algebraMap (MvPolynomial (Fin n) E) K'))
    {m : ℕ} (e : Module.Basis (Fin m) K' L') {I J : Type*} [Fintype I] [Fintype J]
    (w : I → L') (g : J → L') (A : Subalgebra D E) [Module.Finite D A] (hApr : IsPrufer A)
    (σ : MvPolynomial (Fin n) E) (β : (I ⊕ J) × Fin m → MvPolynomial (Fin n) E)
    (hβA : ∀ xk p, (β xk).coeff p ∈ A)
    (hv : ∀ x, algebraMap _ L' σ * Sum.elim w g x = ∑ k, algebraMap _ L' (β (x, k)) * e k)
    (hσ0 : algebraMap (MvPolynomial (Fin n) E) L' σ ≠ 0)
    (y : L') (τ : MvPolynomial (Fin n) D) (hτ0 : algebraMap (MvPolynomial (Fin n) D) L' τ ≠ 0)
    (t : I → MvPolynomial (Fin n) D)
    (hz : algebraMap _ L' τ * y = ∑ i, algebraMap _ L' (t i) * w i)
    (f : J → MvPolynomial (Fin n) E) (hy : y = ∑ j, algebraMap _ L' (f j) * g j) :
    ∃ h' : J → MvPolynomial (Fin n) E, (∀ j p, (h' j).coeff p ∈ A) ∧
      y = ∑ j, algebraMap _ L' (h' j) * g j := by
  classical
  let lin : (Fin m → (MvPolynomial (Fin n) E)) → L' := fun c => ∑ k, algebraMap (MvPolynomial (Fin n) E) L' (c k) * e k
  have lin_inj : ∀ c c', lin c = lin c' → c = c' := fun c c' hcc => by
    have h0 : ∑ k, algebraMap (MvPolynomial (Fin n) E) K' (c k - c' k) • e k = 0 := by
      simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_sub, sub_mul,
        Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hcc
    funext k
    have := Fintype.linearIndependent_iff.mp e.linearIndependent _ h0 k
    exact sub_eq_zero.mp (hK' (by rw [this, map_zero]))
  let η : Fin m → (MvPolynomial (Fin n) E) := fun k => ∑ i, algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) (t i) * β (Sum.inl i, k)
  let γ : J → Fin m → (MvPolynomial (Fin n) E) := fun j k => algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) τ * β (Sum.inr j, k)
  have eA : lin η = algebraMap (MvPolynomial (Fin n) E) L' σ * (algebraMap (MvPolynomial (Fin n) D) L' τ * y) := by
    rw [hz, Finset.mul_sum]
    simp only [lin, η, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hv (Sum.inl i)
    simp only [Sum.elim_inl] at this
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) L' (t i), mul_left_comm, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  have eB : ∀ c : J → (MvPolynomial (Fin n) E), lin (fun k => ∑ j, c j * γ j k) =
      algebraMap (MvPolynomial (Fin n) E) L' σ * (algebraMap (MvPolynomial (Fin n) D) L' τ * ∑ j, algebraMap (MvPolynomial (Fin n) E) L' (c j) * g j) := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [lin, γ, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hv (Sum.inr j)
    simp only [Sum.elim_inr] at this
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) L' τ]
    have h1 : algebraMap (MvPolynomial (Fin n) E) L' σ * (algebraMap (MvPolynomial (Fin n) E) L' (algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) τ) *
        (algebraMap (MvPolynomial (Fin n) E) L' (c j) * g j)) = algebraMap (MvPolynomial (Fin n) E) L' (c j) *
        algebraMap (MvPolynomial (Fin n) E) L' (algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) τ) * (algebraMap (MvPolynomial (Fin n) E) L' σ * g j) := by ring
    rw [h1, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hrel : ∀ k, η k = ∑ j, f j * γ j k := fun k =>
    congrFun (lin_inj _ _ (eA.trans (by rw [eB f, ← hy]))) k
  -- a larger finite Prüfer `A' ⊇ A` containing the coefficients of `f`, and a retraction
  obtain ⟨SA, hSA⟩ := Module.Finite.fg_top (R := D) (M := A)
  obtain ⟨A', hT'A', hA'fin, -⟩ := hdir
    ((Finset.univ.biUnion fun j => (f j).coeffs) ∪ SA.image Subtype.val)
  have hAA' : A ≤ A' := fun a ha => by
    have h1 : (⟨a, ha⟩ : A) ∈ Submodule.span D (SA : Set A) := hSA ▸ Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := A.val.toLinearMap) h1
    rw [← Submodule.span_image] at h2
    have hSA' : Submodule.span D (A.val.toLinearMap '' SA) ≤ Subalgebra.toSubmodule A' := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact hT'A' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    exact hSA' h2
  have : Module.Finite D A' := hA'fin
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := exists_retraction hAA' hApr
  let RA := (MvPolynomial.map (A.val : A →+* E) : MvPolynomial (Fin n) A →+* (MvPolynomial (Fin n) E)).range
  have hβA' : ∀ xk, β xk ∈ RA := fun xk => mem_range_map_val_iff.mpr (hβA xk)
  have hPA : ∀ q : (MvPolynomial (Fin n) D), algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) q ∈ RA := fun q => by
    refine ⟨MvPolynomial.map (algebraMap D A) q, ?_⟩
    rw [MvPolynomial.map_map, halg]
    rfl
  obtain ⟨h', hh'A, hh'rel⟩ := exists_eq_sum_mul_of_retraction hAA' r hr1 hr2 hr3 hr4 η γ f
    (fun k => mem_range_map_val_iff.mp
      (RA.sum_mem fun i _ => RA.mul_mem (hPA _) (hβA' _)))
    (fun j k => mem_range_map_val_iff.mp (RA.mul_mem (hPA _) (hβA' _)))
    (fun j p => by
      by_cases hp : (f j).coeff p = 0
      · rw [hp]; exact A'.zero_mem
      · exact hT'A' (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, MvPolynomial.coeff_mem_coeffs p hp⟩)))
    hrel
  refine ⟨h', hh'A, ?_⟩
  have := (eA.symm.trans ((congrArg lin (funext hh'rel)).trans (eB h')))
  exact mul_left_cancel₀ hτ0 (mul_left_cancel₀ hσ0 this)

omit [IsDomain E] in
/-- An `A[x]`-combination of `g`s lies in the `D[x]`-span of the `C s * gⱼ`, `A = span_D S`. -/
theorem sum_mem_span_of_coeff_mem
    (halg : algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) = map (algebraMap D E))
    {L' : Type u} [CommRing L'] [Algebra (MvPolynomial (Fin n) E) L']
    [Algebra (MvPolynomial (Fin n) D) L']
    [IsScalarTower (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) L']
    {J : Type*} [Fintype J] (g : J → L') (S : Set E) (h' : J → MvPolynomial (Fin n) E)
    (hh' : ∀ j p, (h' j).coeff p ∈ Submodule.span D S) :
    ∑ j, algebraMap _ L' (h' j) * g j ∈ Submodule.span (MvPolynomial (Fin n) D)
      (Set.range fun sj : S × J => algebraMap _ L' (C (sj.1 : E) : MvPolynomial (Fin n) E) * g sj.2) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  have key : ∀ q ∈ Submodule.span (MvPolynomial (Fin n) D)
      ((C : E →+* MvPolynomial (Fin n) E) '' S), algebraMap _ L' q * g j ∈
      Submodule.span (MvPolynomial (Fin n) D) (Set.range fun sj : S × J =>
        algebraMap _ L' (C (sj.1 : E) : MvPolynomial (Fin n) E) * g sj.2) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨s, hs, rfl⟩ := hq
      exact Submodule.subset_span ⟨(⟨s, hs⟩, j), rfl⟩
    | zero => rw [map_zero, zero_mul]; exact Submodule.zero_mem _
    | add q q' _ _ hq hq' => rw [map_add, add_mul]; exact Submodule.add_mem _ hq hq'
    | smul c q _ hq =>
      rw [Algebra.smul_def, map_mul, mul_assoc, ← IsScalarTower.algebraMap_apply,
        ← Algebra.smul_def]
      exact Submodule.smul_mem _ c hq
  exact key _ (mem_span_C_of_coeff_mem halg S (h' j) (hh' j))

/-- **Clearing denominators in a basis.**  For a basis `e` of `L'` over `K' = Frac R` and finitely
many `v x ∈ L'`, there is `σ ≠ 0` in `R` with `σ v x = ∑ₖ βₓₖ eₖ`, `βₓₖ ∈ R`. -/
theorem exists_mul_eq_sum_basis {R K' L' : Type*} [CommRing R] [Field K'] [Field L']
    [Algebra R K'] [IsFractionRing R K'] [Algebra R L'] [Algebra K' L'] [IsScalarTower R K' L']
    {m : ℕ} (e : Module.Basis (Fin m) K' L') {X : Type*} [Finite X] (v : X → L') :
    ∃ σ : R, σ ≠ 0 ∧ ∃ β : X × Fin m → R,
      ∀ x, algebraMap R L' σ * v x = ∑ k, algebraMap R L' (β (x, k)) * e k := by
  obtain ⟨σ, hσ⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun xk : X × Fin m => e.repr (v xk.1) xk.2)
  choose β hβ using hσ
  have : Nontrivial R :=
    ⟨⟨1, 0, fun h => (one_ne_zero : (1 : K') ≠ 0) (by simpa using congrArg (algebraMap R K') h)⟩⟩
  refine ⟨σ, nonZeroDivisors.coe_ne_zero σ, β, fun x => ?_⟩
  conv_lhs => rw [← e.sum_repr (v x)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hb : algebraMap R K' (β (x, k)) = (σ : R) • e.repr (v x) k := hβ (x, k)
  rw [IsScalarTower.algebraMap_apply R K' L', IsScalarTower.algebraMap_apply R K' L' (β _),
    hb, Algebra.smul_def (e.repr (v x) k) (e k), Algebra.smul_def (σ : R) (e.repr (v x) k),
    map_mul, mul_assoc]

end T100336

/-!
## Lyu Corollary 27, abstract assembly

`finite_integralClosure_of_embedding`: with `D ⊆ E` as in Corollary 27, a finite extension `L` of
`Frac(D[x])` embedded into a finite extension `L'` of `Frac(E[x])` in which the integral closure of
`E[x]` is finite: then the integral closure of `D[x]` in `L` is finite.  Combines the clearing of
denominators (`exists_mul_eq_sum_basis`), the descent (`exists_eq_sum_of_descent`) and the kernel
argument (`finite_integralClosure_of_le_fg`).
-/

namespace T100336

open MvPolynomial

/-- The integral closure of `D[x]` in `L` is finite, given an embedding of `L` into a finite
extension `L'` of `Frac(E[x])` in which the integral closure of `E[x]` is finite. -/
theorem finite_integralClosure_of_embedding {D E : Type u} [CommRing D] [IsDomain D] [CommRing E]
    [IsDomain E] [Algebra D E] (hpr : IsPrufer D)
    (hdir : ∀ s : Finset E, ∃ A : Subalgebra D E, (s : Set E) ⊆ A ∧ Module.Finite D A ∧
      IsPrufer A)
    {n : ℕ} [Algebra (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E)]
    (halg : algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) = map (algebraMap D E))
    (hφ : Function.Injective (algebraMap (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E)))
    [Algebra.IsIntegral (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E)]
    {K L K' L' : Type u} [Field K] [Algebra (MvPolynomial (Fin n) D) K]
    [IsFractionRing (MvPolynomial (Fin n) D) K] [Field L] [Algebra (MvPolynomial (Fin n) D) L]
    [Algebra K L] [IsScalarTower (MvPolynomial (Fin n) D) K L] [Module.Finite K L]
    [Field K'] [Field L'] [Algebra (MvPolynomial (Fin n) E) K']
    [IsFractionRing (MvPolynomial (Fin n) E) K'] [Algebra (MvPolynomial (Fin n) E) L']
    [Algebra K' L'] [IsScalarTower (MvPolynomial (Fin n) E) K' L']
    [Algebra (MvPolynomial (Fin n) D) L']
    [IsScalarTower (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) L'] [FiniteDimensional K' L']
    (hfinE : Module.Finite (MvPolynomial (Fin n) E)
      (integralClosure (MvPolynomial (Fin n) E) L'))
    (j : L →+* L') (hι : ∀ p, j (algebraMap (MvPolynomial (Fin n) D) L p) = algebraMap _ L' p) :
    Module.Finite (MvPolynomial (Fin n) D) (integralClosure (MvPolynomial (Fin n) D) L) := by
  classical
  let jₐ : L →ₐ[MvPolynomial (Fin n) D] L' := { j with commutes' := hι }
  let b := Module.finBasis K L
  have hD : ∀ d : D, d ≠ 0 → algebraMap (MvPolynomial (Fin n) D) L (MvPolynomial.C d) ≠ 0 := fun d hd => by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) K L, map_ne_zero_iff _ (algebraMap K L).injective,
      map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) D) K)]
    exact (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr hd
  -- generators of the integral closure of `E[x]` in `L'`, and a `K'`-basis of `L'`
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := (MvPolynomial (Fin n) E)) (M := integralClosure (MvPolynomial (Fin n) E) L')
  let e := Module.finBasis K' L'
  let v : Fin (Module.finrank K L) ⊕ G → L' := Sum.elim (fun i => j (b i)) (fun g => (g : L'))
  obtain ⟨σ, hσ0, β, hv⟩ := exists_mul_eq_sum_basis (R := (MvPolynomial (Fin n) E)) e v
  -- a finite Prüfer subalgebra `A ⊆ E` containing all coefficients of `σ` and `β`
  obtain ⟨A, hTA, hAfin, hApr⟩ := hdir (σ.coeffs ∪ Finset.univ.biUnion fun xk => (β xk).coeffs)
  obtain ⟨SA, hSA⟩ := Module.Finite.fg_top (R := D) (M := A)
  let S : Set E := (SA : Set A).image Subtype.val
  have hAS : ∀ a ∈ A, a ∈ Submodule.span D S := fun a ha => by
    have : (⟨a, ha⟩ : A) ∈ Submodule.span D (SA : Set A) := hSA ▸ Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := A.val.toLinearMap) this
    rwa [← Submodule.span_image] at this
  have hβA : ∀ xk p, (β xk).coeff p ∈ A := fun xk p => by
    by_cases hp : (β xk).coeff p = 0
    · rw [hp]; exact A.zero_mem
    · exact hTA (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨xk, Finset.mem_univ _, MvPolynomial.coeff_mem_coeffs p hp⟩))
  have hinjE : Function.Injective (algebraMap (MvPolynomial (Fin n) E) L') := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) E) K' L']
    exact (algebraMap K' L').injective.comp (IsFractionRing.injective (MvPolynomial (Fin n) E) K')
  let N : Submodule (MvPolynomial (Fin n) D) L' := Submodule.span (MvPolynomial (Fin n) D)
    (Set.range fun sg : S × G => algebraMap (MvPolynomial (Fin n) E) L' (MvPolynomial.C (sg.1 : E)) * (sg.2 : L'))
  refine finite_integralClosure_of_le_fg hpr n j hι hD N (Submodule.fg_span (Set.finite_range _))
    ?_ ?_
  · intro y hy
    have hle : N ≤ (integralClosure (MvPolynomial (Fin n) D) L').toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨s, g⟩, rfl⟩
      exact isIntegral_trans (A := (MvPolynomial (Fin n) E)) _ (isIntegral_algebraMap.mul g.val.property)
    exact hle hy
  intro z hz
  obtain ⟨τ, hτ0, t, ht⟩ := exists_mul_eq_sum_basis (R := (MvPolynomial (Fin n) D)) b (fun _ : Unit => z)
  have hz2 : algebraMap (MvPolynomial (Fin n) D) L' τ * j z = ∑ i, algebraMap (MvPolynomial (Fin n) D) L' (t ((), i)) * j (b i) := by
    have := congrArg j (ht ())
    simpa only [map_sum, map_mul, hι] using this
  have hyE : IsIntegral (MvPolynomial (Fin n) E) (j z) := (hz.map jₐ).tower_top
  have hyG : (⟨j z, hyE⟩ : integralClosure (MvPolynomial (Fin n) E) L') ∈ Submodule.span (MvPolynomial (Fin n) E) (G : Set _) :=
    hG ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_finset'.mp hyG
  have hy : j z = ∑ g : G, algebraMap (MvPolynomial (Fin n) E) L' (f g) * (g : L') := by
    have := congrArg Subtype.val hf
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun g _ => Algebra.smul_def _ _
  have hτ0' : algebraMap (MvPolynomial (Fin n) D) L' τ ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) D) (MvPolynomial (Fin n) E) L', map_ne_zero_iff _ hinjE, map_ne_zero_iff _ hφ]
    exact hτ0
  obtain ⟨h', hh'A, hh'⟩ := exists_eq_sum_of_descent halg hdir (IsFractionRing.injective (MvPolynomial (Fin n) E) K') e
    (fun i => j (b i)) (fun g : G => (g : L')) A hApr σ β hβA hv
    ((map_ne_zero_iff _ hinjE).mpr hσ0) (j z) τ hτ0' (fun i => t ((), i)) hz2 f hy
  rw [hh']
  exact sum_mem_span_of_coeff_mem halg (fun g : G => (g : L')) S h'
    fun g p => hAS _ (hh'A g p)

end T100336

/-!
## Descent of N-2 along a union of finite Prüfer extensions (Lyu Cor 27)

Reference: Lyu 2025 Lemma 17,
Corollary 25, Corollary 27 (§2.1, §2.4).  Both proofs are reorganized around one kernel argument
(`finite_integralClosure_of_le_fg`, above): over `P = D[x]`, `D` Prüfer, the
integral closure of `P` in a field `L` is `N ∩ L` for a finite `P`-module `N` of integral elements
of a larger field `Ω`, i.e. the kernel of `N → Ω ⧸ L`, which is finitely generated because
`Ω ⧸ L` is `D`-torsion-free (coherence, `fg_ker_of_forall_smul_eq_zero`).

* Corollary 25: take `N` = the normalization of `C` (finite over `P` as `C` is N-1).  No Lemma 26,
  Cor 24, flat locus, 053G-for-`B'` or 0367 is needed.
* Corollary 27: embed `L` into a finite extension `L'` of `Frac(E[x])`; take `N` = the
  `D[x]`-span of `A·gⱼ`, where `gⱼ` generate the (finite, by N-2) integral closure of `E[x]` in
  `L'` and `A ⊆ E` is a finite Prüfer subalgebra containing the coefficients of the `gⱼ` and of
  a common denominator in a `Frac(E[x])`-basis of `L'`.  Lemma 17's faithfully flat descent
  (03C4, 090N) is replaced by an `A`-linear retraction `A' → A` of a larger finite Prüfer
  `A' ⊆ E` (`exists_retraction`, trace ideal of a finite projective faithful module); no
  reduced tensor products `M_red` and no Stacks 030C are needed.

Exported:
* `isN1_of_isN1_of_le` — Corollary 25.
* `isN2_mvPolynomial_of_isN2_union` — Corollary 27, for the system of finite Prüfer
  `D`-subalgebras of `E` (directed: every finite subset of `E` lies in one).
-/

namespace T100336

/-- **Lyu Corollary 25.** `D` Prüfer, `P = D[x₁,…,xₙ]`, `B ⊆ C` domains containing and
finite over `P`.  If `C` is N-1, so is `B`. -/
theorem isN1_of_isN1_of_le {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D) (n : ℕ)
    (B C : Type u) [CommRing B] [IsDomain B] [CommRing C] [IsDomain C]
    [Algebra (MvPolynomial (Fin n) D) B] [Algebra (MvPolynomial (Fin n) D) C] [Algebra B C]
    [IsScalarTower (MvPolynomial (Fin n) D) B C]
    [Module.Finite (MvPolynomial (Fin n) D) B] [Module.Finite (MvPolynomial (Fin n) D) C]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) D) B))
    (hBC : Function.Injective (algebraMap B C)) (hC : IsN1 C) : IsN1 B := by
  set P := MvPolynomial (Fin n) D
  intro F _ _ _
  let Ω := FractionRing C
  have hBΩ : Function.Injective ((algebraMap C Ω).comp (algebraMap B C)) :=
    (IsFractionRing.injective C Ω).comp hBC
  let ι : F →+* Ω := IsFractionRing.lift hBΩ
  let _ : Algebra P F := ((algebraMap B F).comp (algebraMap P B)).toAlgebra
  have : IsScalarTower P B F := .of_algebraMap_eq fun _ => rfl
  have hι : ∀ p, ι (algebraMap P F p) = algebraMap P Ω p := fun p => by
    change ι (algebraMap B F (algebraMap P B p)) = _
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hD : ∀ d : D, d ≠ 0 → algebraMap P F (MvPolynomial.C d) ≠ 0 := fun d hd => by
    change algebraMap B F (algebraMap P B _) ≠ 0
    rw [map_ne_zero_iff _ (IsFractionRing.injective B F), map_ne_zero_iff _ hinj]
    exact (map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr hd
  have hC' : Module.Finite C (integralClosure C Ω) := hC Ω
  have : Module.Finite P (integralClosure C Ω) := Module.Finite.trans C _
  have hfinP : Module.Finite P (integralClosure P F) := by
    refine finite_integralClosure_of_le_fg hpr n ι hι hD
      ((integralClosure C Ω).toSubmodule.restrictScalars P) ?_ ?_ ?_
    · exact Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite P (integralClosure C Ω)))
    · intro y hy
      exact isIntegral_trans (A := C) y hy
    · intro z hz
      have : IsIntegral P (ι z) := by
        let ιₐ : F →ₐ[P] Ω := { ι with commutes' := hι }
        exact hz.map ιₐ
      exact this.tower_top
  have heq : (integralClosure P F).toSubmodule =
      (integralClosure B F).toSubmodule.restrictScalars P := by
    ext x
    simp only [Subalgebra.mem_toSubmodule, Submodule.restrictScalars_mem, mem_integralClosure_iff]
    exact ⟨fun h => h.tower_top, fun h => isIntegral_trans (A := B) x h⟩
  have : Module.Finite P (integralClosure B F) :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ heq)
  exact Module.Finite.of_restrictScalars_finite P B _

/-- **Lyu Corollary 27.** Let `D ⊆ E` be domains, `D` Prüfer, such that every finite subset
of `E` lies in a `D`-subalgebra of `E` which is finite over `D` and Prüfer.  If `E[x₁,…,xₙ]` is
N-2 then so is `D[x₁,…,xₙ]`. -/
theorem isN2_mvPolynomial_of_isN2_union {D E : Type u} [CommRing D] [IsDomain D] [CommRing E]
    [IsDomain E] [Algebra D E] (hinj : Function.Injective (algebraMap D E)) (hpr : IsPrufer D)
    (hdir : ∀ s : Finset E, ∃ A : Subalgebra D E, (s : Set E) ⊆ A ∧ Module.Finite D A ∧
      IsPrufer A)
    (n : ℕ) (h : IsN2 (MvPolynomial (Fin n) E)) : IsN2 (MvPolynomial (Fin n) D) := by
  classical
  set P := MvPolynomial (Fin n) D
  set PE := MvPolynomial (Fin n) E
  let _ : Algebra P PE := (MvPolynomial.map (algebraMap D E)).toAlgebra
  have halg : algebraMap P PE = MvPolynomial.map (algebraMap D E) := rfl
  have hφ : Function.Injective (algebraMap P PE) := MvPolynomial.map_injective _ hinj
  have : Algebra.IsIntegral D E := ⟨fun x => by
    obtain ⟨A, hA, hfin, -⟩ := hdir {x}
    have : IsIntegral D (⟨x, hA (by simp)⟩ : A) := Algebra.IsIntegral.isIntegral _
    exact this.map A.val⟩
  have : Algebra.IsIntegral P PE := isIntegral_mvPolynomial_map halg
  intro K _ _ _ L _ _ _ _ hKL
  let K' := FractionRing PE
  let ψ : K →+* K' := IsFractionRing.lift (g := (algebraMap PE K').comp (algebraMap P PE))
    ((IsFractionRing.injective PE K').comp hφ)
  let Ω := AlgebraicClosure K'
  let _ : Algebra K Ω := ((algebraMap K' Ω).comp ψ).toAlgebra
  let j₀ : L →ₐ[K] Ω := IsAlgClosed.lift
  let b := Module.finBasis K L
  let L' : IntermediateField K' Ω := IntermediateField.adjoin K' (Set.range (j₀ ∘ b))
  have : FiniteDimensional K' L' := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hfinE : Module.Finite PE (integralClosure PE L') := h K' L' inferInstance
  have : IsScalarTower P PE L' := .of_algebraMap_eq fun x => rfl
  have : IsScalarTower PE K' L' := inferInstance
  -- the embedding `L → L'`
  have hj : ∀ z, j₀ z ∈ L' := fun z => by
    rw [← b.sum_repr z, map_sum]
    refine L'.sum_mem fun i _ => ?_
    rw [map_smul, Algebra.smul_def]
    refine L'.mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    exact L'.algebraMap_mem (ψ _)
  let j : L →+* L' := j₀.toRingHom.codRestrict L'.toSubalgebra hj
  have hι : ∀ p, j (algebraMap P L p) = algebraMap P L' p := fun p => by
    apply Subtype.ext
    change j₀ (algebraMap P L p) = algebraMap P Ω p
    rw [IsScalarTower.algebraMap_apply P K L, AlgHom.commutes]
    change algebraMap K' Ω (ψ (algebraMap P K p)) = _
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  exact finite_integralClosure_of_embedding (K := K) (K' := K') hpr hdir halg hφ hfinE j hι

end T100336

end DartLean
