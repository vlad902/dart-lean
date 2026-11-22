module

public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import DartLean.Slop.Dimension.LocalAnnihilatorDomain
public import DartLean.Slop.ChainConditions.BassTheoremP
public import DartLean.Slop.Valuation.CoherentNormalPrufer
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

@[expose] public section

/-!
# Commutative rings of (weak) global dimension two (Glaz, *Commutative Coherent Rings*, §6.3, §8.1)

Shared infrastructure for `T_100294`, `T_100295`, `T_100410`.

* `projective_ker_of_globalDimension_le_two` : gl.dim `≤ 2` ⟹ the kernel of any surjection
  `Rⁿ ↠ I` onto a left ideal is projective (any ring).
* `projective_ker_of_weakGlobalDim_le_two` : the same from weak gl.dim `≤ 2` when the kernel is
  finitely presented (any ring; via character modules, no `Tor`).
* `fg_of_projective_of_le_pi` : a projective submodule of `Rⁿ` over a commutative domain is
  finitely generated (Vasconcelos' finite-rank argument, done with a maximal independent family
  instead of the fraction field).
* `exists_dvd_mul_of_projective` : a nonzero projective ideal `J` of a commutative domain is
  "locally principal": for every proper ideal `p` there are `c ∈ J`, `s ∉ p` with `c ∣ s y` for
  all `y ∈ J`.
* `isGCDMonoid_of_inf_principal` : a domain in which `aR ∩ bR` is principal for all `a, b ≠ 0`
  is a GCD domain.
* `eq_zero_or_isRegular_of_projective_annihilator` : in a commutative local ring, a projective
  annihilator `ann(x)` forces `x = 0` or `ann(x) = 0` (Bass: `J P ≠ P`).
-/

universe u

open CategoryTheory

namespace DartLean

namespace GlazDimTwo

section Ring

variable {R : Type u} [Ring R]

/-- **gl.dim `≤ 2` ⟹ second syzygies of cyclic modules are projective**: the kernel of any
surjection `Rⁿ ↠ I` onto a left ideal is projective. -/
theorem projective_ker_of_globalDimension_le_two (h : globalDimension.{u} R ≤ 2) (I : Ideal R)
    {n : ℕ} (π : (Fin n → R) →ₗ[R] I) (hπ : Function.Surjective π) :
    Module.Projective R (LinearMap.ker π) := by
  have h3 : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 2 :=
    (globalDimension_le_iff R 2).mp (by exact_mod_cast h) _
  have : HasProjectiveDimensionLT (idealShortComplex I).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (CategoryTheory.Projective (ModuleCat.of R R)))
  have hR : HasProjectiveDimensionLT (idealShortComplex I).X₂ 2 :=
    hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  have hI : HasProjectiveDimensionLT (ModuleCat.of R I) 2 :=
    (idealShortComplex_shortExact I).hasProjectiveDimensionLT_X₁ 2 hR h3
  have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker π)) 1 :=
    (kerShortComplex_shortExact π hπ).hasProjectiveDimensionLT_X₁ 1
      (hasProjectiveDimensionLT_pi n 0) hI
  exact (IsProjective.iff_projective (R := R) _).mpr
    (projective_iff_hasProjectiveDimensionLT_one.mpr hK)

/-- **Weak gl.dim `≤ 2` ⟹ finitely presented second syzygies of cyclic modules are
projective**: the kernel of a surjection `Rⁿ ↠ I` onto a left ideal, if finitely presented, is
projective.  Dualize `0 → I → R → R/I → 0` and `0 → K → Rⁿ → I → 0` into character modules
(`id (R/I)⁺ < 3`), shift twice, and use `projective_of_baer_rightDual`. -/
theorem projective_ker_of_weakGlobalDim_le_two (h : weakGlobalDim R ≤ 2) (I : Ideal R)
    {n : ℕ} (π : (Fin n → R) →ₗ[R] I) (hπ : Function.Surjective π)
    [Module.FinitePresentation R (LinearMap.ker π)] :
    Module.Projective R (LinearMap.ker π) := by
  have h3 : HasFlatDimensionLT 3 (ModuleCat.of R (R ⧸ I)) :=
    (weakGlobalDim_le_natCast_iff R 2).mp (by exact_mod_cast h) _
  have hd3 := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT 3 _ h3
  have hS1 := dualShortComplex_shortExact I.subtype I.mkQ
    (fun k ↦ (Submodule.Quotient.mk_eq_zero I).mpr k.property) (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_mkQ I) (Submodule.mkQ_surjective I)
  have hRinj : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R R)) 2 := by
    have : Module.Injective Rᵐᵒᵖ (RightDual R R) :=
      (baer_rightDual_of_isFlat (isFlat_of_projective (R := R) R)).injective
    have := Module.injective_object_of_injective_module Rᵐᵒᵖ (RightDual R R)
    have := injective_iff_hasInjectiveDimensionLT_one.mp this
    exact hasInjectiveDimensionLT_of_ge _ 1 2 (by omega)
  have hI : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R I)) 2 :=
    hS1.hasInjectiveDimensionLT_X₃ 2 hRinj hd3
  have hS2 := dualShortComplex_shortExact (LinearMap.ker π).subtype π
    (fun x ↦ LinearMap.mem_ker.mp x.property) (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map π) hπ
  have hK : HasInjectiveDimensionLT
      (ModuleCat.of Rᵐᵒᵖ (RightDual R (LinearMap.ker π))) 1 :=
    hS2.hasInjectiveDimensionLT_X₃ 1 (hasInjectiveDimensionLT_rightDual_pi n 0) hI
  have hinj : Injective (ModuleCat.of Rᵐᵒᵖ (RightDual R (LinearMap.ker π))) :=
    injective_iff_hasInjectiveDimensionLT_one.mpr hK
  have : Module.Injective Rᵐᵒᵖ (RightDual R (LinearMap.ker π)) :=
    Module.injective_module_of_injective_object _ _
  obtain ⟨b, a, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' R (LinearMap.ker π)
  exact projective_of_baer_rightDual f hf g (LinearMap.exact_iff.mp hfg).symm
    (Module.Baer.of_injective this)

/-- `projective_ker_of_globalDimension_le_two` for an arbitrary `π : Rⁿ → R`. -/
theorem projective_ker_of_globalDimension_le_two' (h : globalDimension.{u} R ≤ 2) {n : ℕ}
    (π : (Fin n → R) →ₗ[R] R) : Module.Projective R (LinearMap.ker π) := by
  have := projective_ker_of_globalDimension_le_two h (LinearMap.range π) π.rangeRestrict
    π.surjective_rangeRestrict
  exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict π))

/-- `projective_ker_of_weakGlobalDim_le_two` for an arbitrary `π : Rⁿ → R`. -/
theorem projective_ker_of_weakGlobalDim_le_two' (h : weakGlobalDim R ≤ 2) {n : ℕ}
    (π : (Fin n → R) →ₗ[R] R) [Module.FinitePresentation R (LinearMap.ker π)] :
    Module.Projective R (LinearMap.ker π) := by
  have : Module.FinitePresentation R (LinearMap.ker π.rangeRestrict) :=
    Module.FinitePresentation.of_equiv (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict π)).symm
  have := projective_ker_of_weakGlobalDim_le_two h (LinearMap.range π) π.rangeRestrict
    π.surjective_rangeRestrict
  exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict π))

end Ring

section CommRing

variable {R : Type u} [CommRing R]

/-- **A projective annihilator in a commutative local ring** (Bass): if `ann(x)` is projective
then `x = 0` or `x` is a nonzerodivisor.  The dual-basis coordinates of elements of `ann(x)` lie
in `ann(x)`, which is inside the maximal ideal unless `x = 0`, so `ann(x) = 𝔪 · ann(x)`. -/
theorem eq_zero_or_isRegular_of_projective_annihilator [IsLocalRing R] (x : R)
    (hP : Module.Projective R (leftAnnihilator ({x} : Set R))) :
    x = 0 ∨ ∀ y : R, x * y = 0 → y = 0 := by
  set P := leftAnnihilator ({x} : Set R)
  have hmemP : ∀ y : R, y ∈ P ↔ y * x = 0 := fun y ↦ by
    simp [P, leftAnnihilator_singleton_eq_ker]
  by_cases hx : x = 0
  · exact Or.inl hx
  refine Or.inr fun y hy ↦ ?_
  by_contra hy0
  have hyP : y ∈ P := (hmemP y).mpr (by rw [mul_comm]; exact hy)
  have : Nontrivial P := ⟨⟨⟨y, hyP⟩, 0, fun h ↦ hy0 (congrArg Subtype.val h)⟩⟩
  apply jacobson_smul_top_ne_top_of_projective (R := R) P
  refine eq_top_iff.mpr fun p _ ↦ ?_
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  have hpc : ∑ q ∈ (s p).support, (s p) q • q = p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hs p
  rw [← hpc]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
  -- the coordinate `(s p) q` is killed by `x`, so it is not a unit
  have hxs : x * (s p) q = 0 := by
    have hxp : x • p = 0 := Subtype.ext (by
      simpa [mul_comm] using (hmemP p).mp p.property)
    have := congrArg (fun z ↦ s z q) hxp
    simpa using this
  refine IsLocalRing.mem_jacobson_of_not_isUnit fun hu ↦ hx ?_
  simpa using hu.mul_right_cancel (by simpa [mul_comm] using hxs)

/-- **A projective submodule of `Rⁿ` over a commutative domain is finitely generated.**

Take a maximal linearly independent subset `S ⊆ K` (finite, since `Rⁿ` has the strong rank
condition) and a dual basis `s : K → K →₀ R`.  Every `x ∈ K` has `a x ∈ span S` for some `a ≠ 0`,
so the support of `s x = a⁻¹ s (a x)` lies in the finite union of the supports of `s k`, `k ∈ S`;
hence `K` is spanned by that finite set. -/
theorem fg_of_projective_of_le_pi [IsDomain R] {n : ℕ} (K : Submodule R (Fin n → R))
    [hK : Module.Projective R K] : K.FG := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hK
  have hsum : ∀ x : K, ∑ q ∈ (s x).support, (s x) q • q = x := fun x ↦ by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using congrArg (· x) hs
  obtain ⟨S, hind, hmax⟩ := exists_maximal_linearIndepOn R (id : K → K)
  have hSfin : S.Finite := by
    have hli : LinearIndependent R (fun x : S ↦ ((x : K) : Fin n → R)) :=
      (hind.linearIndependent).map' K.subtype (Submodule.ker_subtype K)
    by_contra hinf
    have : Infinite S := Set.infinite_coe_iff.mpr hinf
    exact Module.Finite.not_linearIndependent_of_infinite _ hli
  set T : Finset K := hSfin.toFinset.biUnion fun k ↦ (s k).support
  -- every element of `span S` has `s`-support inside `T`
  have hspan : ∀ z ∈ Submodule.span R S, (s z).support ⊆ T := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem k hk =>
      intro q hq
      exact Finset.mem_biUnion.mpr ⟨k, hSfin.mem_toFinset.mpr hk, hq⟩
    | zero => simp
    | add z w _ _ hz hw =>
      rw [map_add]
      exact Finsupp.support_add.trans (Finset.union_subset hz hw)
    | smul r z _ hz =>
      rw [map_smul]
      exact Finsupp.support_smul.trans hz
  have hall : ∀ x : K, (s x).support ⊆ T := by
    intro x
    by_cases hx : x ∈ S
    · exact hspan x (Submodule.subset_span hx)
    · obtain ⟨a, ha, hax⟩ := hmax x hx
      rw [Set.image_id] at hax
      have := hspan _ hax
      rwa [map_smul, Finsupp.support_smul_eq ha] at this
  rw [← Module.Finite.iff_fg, Module.finite_def]
  refine ⟨T, eq_top_iff.mpr fun x _ ↦ ?_⟩
  rw [← hsum x]
  exact Submodule.sum_mem _ fun q hq ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (hall x hq)))

/-- **A nonzero projective ideal of a commutative domain is locally principal**: for every
proper ideal `p` there are `c ∈ J` and `s ∉ p` with `c ∣ s y` for all `y ∈ J`. -/
theorem exists_dvd_mul_of_projective [IsDomain R] (J : Ideal R) [Module.Projective R J]
    (hJ : J ≠ ⊥) (p : Ideal R) (hp : p ≠ ⊤) :
    ∃ c ∈ J, ∃ s ∉ p, ∀ y ∈ J, c ∣ s * y := by
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨n, ψ, i, hsum⟩ := Ideal.trace_eq_one_of_projective J ⟨x, hxJ⟩ hx0
  obtain ⟨k, hk⟩ : ∃ k, ψ k (i k) ∉ p := by
    by_contra! hall
    exact hp ((Ideal.eq_top_iff_one p).mpr (hsum ▸ Ideal.sum_mem p fun k _ ↦ hall k))
  refine ⟨i k, (i k).property, ψ k (i k), hk, fun y hy ↦ ⟨ψ k ⟨y, hy⟩, ?_⟩⟩
  have := Ideal.mul_apply_comm J (ψ k) (i k) ⟨y, hy⟩
  rw [this, mul_comm]

/-- In a local domain a nonzero projective ideal is principal. -/
theorem exists_eq_span_of_projective [IsDomain R] [IsLocalRing R] (J : Ideal R)
    [Module.Projective R J] (hJ : J ≠ ⊥) : ∃ c, J = Ideal.span {c} := by
  obtain ⟨c, hc, s, hs, hdvd⟩ :=
    exists_dvd_mul_of_projective J hJ (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hsu : IsUnit s := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal s).mpr h)
  refine ⟨c, le_antisymm (fun y hy ↦ ?_) ((Ideal.span_singleton_le_iff_mem J).mpr hc)⟩
  exact Ideal.mem_span_singleton.mpr ((hsu.dvd_mul_left).mp (hdvd y hy))

/-- **A domain in which `aR ∩ bR` is principal for all nonzero `a, b` is a GCD domain.** -/
theorem isGCDMonoid_of_inf_principal [IsDomain R]
    (h : ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ c, Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {c}) :
    IsGCDMonoid R := by
  classical
  refine ⟨gcdMonoidOfExistsLCM fun a b ↦ ?_⟩
  by_cases ha : a = 0
  · exact ⟨0, fun d ↦ by subst ha; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
      rw [zero_dvd_iff.mp h]; exact dvd_zero b⟩⟩⟩
  by_cases hb : b = 0
  · exact ⟨0, fun d ↦ by subst hb; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
      rw [zero_dvd_iff.mp h]; exact dvd_zero a, h⟩⟩⟩
  obtain ⟨c, hc⟩ := h a b ha hb
  refine ⟨c, fun d ↦ ?_⟩
  have := congrArg (d ∈ ·) hc
  simpa [Ideal.mem_span_singleton] using this

/-- The map `ker (R² → R, v ↦ v₀ a + v₁ b) → aR ∩ bR`, `v ↦ v₀ a`. -/
noncomputable def kerPairMap (a b : R) (π : (Fin 2 → R) →ₗ[R] R)
    (hπ : ∀ v, π v = v 0 * a + v 1 * b) :
    LinearMap.ker π →ₗ[R] (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) where
  toFun v := ⟨(v : Fin 2 → R) 0 * a, by
    refine ⟨Ideal.mem_span_singleton.mpr (dvd_mul_left a _), ?_⟩
    have hv : π v = 0 := v.property
    rw [hπ] at hv
    rw [eq_neg_of_add_eq_zero_left hv]
    exact neg_mem (Ideal.mem_span_singleton.mpr (dvd_mul_left b _))⟩
  map_add' v w := Subtype.ext (by simp [add_mul])
  map_smul' r v := Subtype.ext (by simp [mul_assoc])

theorem kerPairMap_apply (a b : R) (π : (Fin 2 → R) →ₗ[R] R)
    (hπ : ∀ v, π v = v 0 * a + v 1 * b) (v : LinearMap.ker π) :
    (kerPairMap a b π hπ v : R) = (v : Fin 2 → R) 0 * a := rfl

/-- For nonzero `a, b` in a domain, `ker (R² → (a, b))` is isomorphic to `aR ∩ bR`. -/
noncomputable def kerPairEquiv [IsDomain R] (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (π : (Fin 2 → R) →ₗ[R] R) (hπ : ∀ v, π v = v 0 * a + v 1 * b) :
    LinearMap.ker π ≃ₗ[R] (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) :=
  LinearEquiv.ofBijective (kerPairMap a b π hπ)
    ⟨fun v w hvw ↦ by
      have h0 : (v : Fin 2 → R) 0 = (w : Fin 2 → R) 0 := by
        have := congrArg Subtype.val hvw
        rw [kerPairMap_apply, kerPairMap_apply] at this
        exact mul_right_cancel₀ ha this
      have hv : π v = 0 := v.property
      have hw : π w = 0 := w.property
      rw [hπ] at hv hw
      have h1 : (v : Fin 2 → R) 1 = (w : Fin 2 → R) 1 := by
        refine mul_right_cancel₀ hb ?_
        rw [eq_neg_of_add_eq_zero_right hv, eq_neg_of_add_eq_zero_right hw, h0]
      exact Subtype.ext (funext fun i ↦ by fin_cases i <;> assumption),
    by
      rintro ⟨y, hy⟩
      obtain ⟨hya, hyb⟩ := Submodule.mem_inf.mp hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hya
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hyb
      refine ⟨⟨![r, -t], ?_⟩, Subtype.ext ?_⟩
      · change π _ = 0
        rw [hπ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [mul_comm r a, ht]
        ring
      · rw [kerPairMap_apply]
        simp [mul_comm]⟩

/-- The linear map `R² → R`, `v ↦ v₀ a + v₁ b`. -/
noncomputable def pairMap (a b : R) : (Fin 2 → R) →ₗ[R] R :=
  (LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight b

theorem pairMap_apply (a b : R) (v : Fin 2 → R) : pairMap a b v = v 0 * a + v 1 * b := by
  simp [pairMap, smul_eq_mul]

/-- **Glaz 6.3.4 (domain case)**: a commutative domain of global dimension `≤ 2` is coherent.
For a f.g. ideal `I` and `π : Rⁿ ↠ I`, `ker π` is projective (`pd I ≤ 1`), hence finitely
generated (`fg_of_projective_of_le_pi`), so `I` is finitely presented. -/
theorem coherent_of_globalDimension_le_two [IsDomain R] (h : globalDimension.{u} R ≤ 2) :
    ∀ I : Ideal R, I.FG → Module.FinitePresentation R I := by
  intro I hI
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R I
  have := projective_ker_of_globalDimension_le_two h I π hπ
  exact Module.finitePresentation_of_surjective π hπ (fg_of_projective_of_le_pi _)

/-- **Glaz 6.3.3, step 1**: a commutative local ring of global dimension `≤ 2` is a domain. -/
theorem isDomain_of_globalDimension_le_two [IsLocalRing R] (h : globalDimension.{u} R ≤ 2) :
    IsDomain R := by
  have : NoZeroDivisors R := ⟨fun {x y} hxy ↦ by
    rcases eq_zero_or_isRegular_of_projective_annihilator x
      (projective_leftAnnihilator_of_globalDimension_le_two h x) with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hx y hxy)⟩
  exact NoZeroDivisors.to_isDomain R

/-- In a domain whose kernels `ker (R² → (a, b))` are projective, `aR ∩ bR` is projective. -/
theorem projective_inf_of_projective_ker [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    [Module.Projective R (LinearMap.ker (pairMap a b))] :
    Module.Projective R (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) :=
  Module.Projective.of_equiv (kerPairEquiv a b ha hb (pairMap a b) (pairMap_apply a b))

theorem inf_ne_bot [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ⟨a * b, ⟨?_, ?_⟩, mul_ne_zero ha hb⟩
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right a b)
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_left b a)

/-- **Glaz 6.3.3, step 3**: a commutative local domain of global dimension `≤ 2` is a GCD
domain: `aR ∩ bR ≅ ker (R² → (a, b))` is projective, hence principal. -/
theorem isGCDMonoid_of_globalDimension_le_two [IsDomain R] [IsLocalRing R]
    (h : globalDimension.{u} R ≤ 2) : IsGCDMonoid R := by
  refine isGCDMonoid_of_inf_principal fun a b ha hb ↦ ?_
  have := projective_ker_of_globalDimension_le_two' h (pairMap a b)
  have := projective_inf_of_projective_ker ha hb
  exact exists_eq_span_of_projective _ (inf_ne_bot ha hb)

/-- If every `aR ∩ bR` (`a, b ≠ 0`) is projective, then in every localization `R_p` the
intersection of two nonzero principal ideals is principal. -/
theorem inf_principal_localization [IsDomain R]
    (hJ : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      Module.Projective R (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R))
    (p : Ideal R) [p.IsPrime] (α β : Localization.AtPrime p) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ γ, Ideal.span {α} ⊓ Ideal.span {β} = Ideal.span {γ} := by
  have hspan : ∀ (x : R) (u : p.primeCompl),
      Ideal.span {IsLocalization.mk' (Localization.AtPrime p) x u} =
        (Ideal.span {x}).map (algebraMap R (Localization.AtPrime p)) := by
    intro x u
    rw [Ideal.map_span, Set.image_singleton, ← IsLocalization.mk'_spec (Localization.AtPrime p) x u,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ u)]
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl α
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl β
  have ha : a ≠ 0 := fun h ↦ hα (by simp [h])
  have hb : b ≠ 0 := fun h ↦ hβ (by simp [h])
  have := hJ a b ha hb
  obtain ⟨c, hc, w, hw, hdvd⟩ :=
    exists_dvd_mul_of_projective _ (inf_ne_bot ha hb) p Ideal.IsPrime.ne_top'
  refine ⟨algebraMap R _ c, ?_⟩
  rw [hspan, hspan, ← IsLocalization.map_inf p.primeCompl]
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hc))
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  have hu : IsUnit (algebraMap R (Localization.AtPrime p) w) :=
    IsLocalization.map_units _ (⟨w, hw⟩ : p.primeCompl)
  have := map_dvd (algebraMap R (Localization.AtPrime p)) (hdvd y hy)
  rw [map_mul] at this
  exact hu.dvd_mul_left.mp this

/-- **Glaz 8.1.8**: a coherent commutative domain of weak global dimension `≤ 2` is integrally
closed.  `aR ∩ bR ≅ ker (R² → (a, b))` is finitely presented (coherence) and flat-dimension-zero
(`wgd ≤ 2`), hence projective; so every `R_𝔪` has principal `αR ∩ βR`, is a GCD domain, hence
integrally closed. -/
theorem isIntegrallyClosed_of_weakGlobalDim_le_two [IsDomain R]
    (hcoh : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (h : weakGlobalDim R ≤ 2) :
    IsIntegrallyClosed R := by
  have hJ : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      Module.Projective R (Ideal.span {a} ⊓ Ideal.span {b} : Ideal R) := by
    intro a b ha hb
    have := hcoh _ (CoherentNormal.fg_inf_span_singleton_of_coherent hcoh a b)
    have : Module.FinitePresentation R (LinearMap.ker (pairMap a b)) :=
      Module.FinitePresentation.of_equiv
        (kerPairEquiv a b ha hb (pairMap a b) (pairMap_apply a b)).symm
    have := projective_ker_of_weakGlobalDim_le_two' h (pairMap a b)
    exact projective_inf_of_projective_ker ha hb
  refine IsIntegrallyClosed.of_localization_maximal fun p _ _ ↦ ?_
  have : IsGCDMonoid (Localization.AtPrime p) :=
    isGCDMonoid_of_inf_principal (inf_principal_localization hJ p)
  infer_instance

end CommRing

end GlazDimTwo

end DartLean
