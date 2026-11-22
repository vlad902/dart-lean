module

public import DartLean.Slop.Injectivity.FIPrimeSDI
public import DartLean.Slop.RingTheorems.T_214

@[expose] public section

universe u v w

namespace DartLean

/-! # Simple left FI-injective rings are left self-injective

Engine for **`T_101165`**.  Left-handed throughout (left ideals are `Ideal R`).

* `FISimpleSI.RelInj M N` — `M` is `N`-injective (every map from a submodule of `N` to `M`
  extends to `N`); closed under injective images of the source (`relInj_of_injective`) and finite
  direct sums of the source (`relInj_prod`, `relInj_pi`, Anderson–Fuller Prop. 16.13).
* `FISimpleSI.relInj_span_of_QI` — `QI f` (from `FIPrimeSDI`) says `R f` is `R f`-injective.
* `FISimpleSI.baer_of_full` — if `R f` is quasi-injective and `f` is full
  (`1 = ∑ aᵢ f bᵢ`), then `R` is left self-injective: `R ↪ (R f)ⁿ`, `r ↦ (r aᵢ f)ᵢ`, so `R f` is
  `R`-injective, and Baer's criterion for `R` follows coordinatewise.
* `FISimpleSI.injective_of_isSimpleRing` — simple + left FI-injective ⟹ left self-injective.
-/

/-- **A simple ring is left nonsingular.** The left singular ideal is two-sided, hence `⊥` or `⊤`;
if it were `⊤` then `1` would be singular, i.e. `l(1) = 0` would be an essential left ideal, which
it is not in a nontrivial ring (`⊥ ⊓ ⊤ = ⊥`). -/
theorem isLeftNonsingular_of_isSimpleRing (R : Type*) [Ring R] [IsSimpleRing R] :
    IsLeftNonsingular R := by
  rw [isLeftNonsingular_iff_singularIdeal_eq_bot]
  by_contra hI
  have hess : IsEssential (leftAnnihilator ({1} : Set R)) :=
    mem_singularIdeal.mp (IsSimpleRing.one_mem_of_ne_bot _ hI)
  have hbot : leftAnnihilator ({1} : Set R) = ⊥ := by
    refine eq_bot_iff.mpr fun r hr => ?_
    have h1 := mem_leftAnnihilator.mp hr 1 (Set.mem_singleton _)
    rw [mul_one] at h1
    simpa using h1
  rw [hbot] at hess
  exact hess ⊤ top_ne_bot (bot_inf_eq ⊤)

namespace FISimpleSI

open IdealHomExtension

section RelInj

variable (R : Type u) [Ring R]

/-- `M` is `N`-injective: every homomorphism from a submodule of `N` into `M` extends to `N`. -/
def RelInj (M : Type v) (N : Type w) [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] : Prop :=
  ∀ (K : Submodule R N) (g : K →ₗ[R] M), ∃ h : N →ₗ[R] M, ∀ k : K, h k = g k

variable {R}
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Relative injectivity passes to (modules embedding into) submodules. -/
theorem relInj_of_injective {N N' : Type w} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (i : N' →ₗ[R] N) (hi : Function.Injective i) (h : RelInj R M N) :
    RelInj R M N' := by
  intro K g
  let e : K ≃ₗ[R] K.map i := Submodule.equivMapOfInjective i hi K
  obtain ⟨h', hh'⟩ := h (K.map i) (g ∘ₗ e.symm.toLinearMap)
  refine ⟨h' ∘ₗ i, fun k => ?_⟩
  have hk : (⟨i k, Submodule.mem_map_of_mem k.property⟩ : K.map i) = e k := rfl
  simp only [LinearMap.comp_apply]
  rw [show i k = ((e k : K.map i) : N) from rfl, hh']
  simp

/-- Relative injectivity is closed under binary direct sums of the source. -/
theorem relInj_prod {N₁ N₂ : Type w} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂]
    [Module R N₂] (h₁ : RelInj R M N₁) (h₂ : RelInj R M N₂) : RelInj R M (N₁ × N₂) := by
  intro K g
  let K₁ : Submodule R N₁ := K.comap (LinearMap.inl R N₁ N₂)
  let g₁ : K₁ →ₗ[R] M := g ∘ₗ (LinearMap.inl R N₁ N₂).restrict (p := K₁) (q := K) fun _ hx => hx
  obtain ⟨k₁, hk₁⟩ := h₁ K₁ g₁
  let g' : K →ₗ[R] M := g - k₁ ∘ₗ LinearMap.fst R N₁ N₂ ∘ₗ K.subtype
  let φ : K →ₗ[R] K.map (LinearMap.snd R N₁ N₂) := (LinearMap.snd R N₁ N₂).submoduleMap K
  have hφ : Function.Surjective φ := LinearMap.submoduleMap_surjective _ _
  have hker : LinearMap.ker φ ≤ LinearMap.ker g' := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hx2 : (x : N₁ × N₂).2 = 0 := congrArg Subtype.val hx
    have hmem : (x : N₁ × N₂).1 ∈ K₁ := by
      change ((x : N₁ × N₂).1, (0 : N₂)) ∈ K
      rw [← hx2]
      exact x.property
    have := hk₁ ⟨_, hmem⟩
    simp only [g', LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.fst_apply]
    rw [this]
    simp only [g₁, LinearMap.comp_apply]
    rw [sub_eq_zero]
    congr 1
    exact Subtype.ext (Prod.ext rfl hx2)
  let g₂ : K.map (LinearMap.snd R N₁ N₂) →ₗ[R] M :=
    (LinearMap.ker φ).liftQ g' hker ∘ₗ (φ.quotKerEquivOfSurjective hφ).symm.toLinearMap
  have hg₂ : ∀ x : K, g₂ (φ x) = g' x := by
    intro x
    simp only [g₂, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show (φ.quotKerEquivOfSurjective hφ).symm (φ x) = Submodule.Quotient.mk x from
      (φ.quotKerEquivOfSurjective hφ).symm_apply_eq.mpr rfl, Submodule.liftQ_apply]
  obtain ⟨k₂, hk₂⟩ := h₂ _ g₂
  refine ⟨k₁ ∘ₗ LinearMap.fst R N₁ N₂ + k₂ ∘ₗ LinearMap.snd R N₁ N₂, fun x => ?_⟩
  have h2 := hk₂ (φ x)
  rw [hg₂] at h2
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  have : ((φ x : K.map (LinearMap.snd R N₁ N₂)) : N₂) = (x : N₁ × N₂).2 := rfl
  rw [← this, h2]
  simp [g']

/-- Every module is relatively injective with respect to the zero module. -/
theorem relInj_of_subsingleton {N : Type w} [AddCommGroup N] [Module R N] [Subsingleton N] :
    RelInj R M N := fun K g => ⟨0, fun k => by
  rw [Subsingleton.elim k 0]; simp⟩

/-- A quasi-injective module is injective relative to its finite powers
(Anderson–Fuller, *Rings and Categories of Modules*, Prop. 16.13). -/
theorem relInj_pi (hM : RelInj R M M) (ι : Type) [Finite ι] : RelInj R M (ι → M) := by
  have := Fintype.ofFinite ι
  refine Fintype.induction_empty_option (P := fun t _ => RelInj R M (t → M))
    (fun α β _ e h => ?_) ?_ (fun α _ h => ?_) ι
  · exact relInj_of_injective (LinearEquiv.funCongrLeft R M e).toLinearMap
      (LinearEquiv.injective _) h
  · exact relInj_of_subsingleton
  · exact relInj_of_injective (LinearEquiv.piOptionEquivProd (R := R) (M := fun _ : Option α => M)).toLinearMap
      (LinearEquiv.injective _) (relInj_prod hM h)

end RelInj

variable {R : Type u} [Ring R]

/-- `QI f` (quasi-injectivity of `R f`, elementwise) gives `RelInj` for the module `R f`. -/
theorem relInj_span_of_QI {f : R} (hf : IsIdempotentElem f) (hQI : FIPrimeSDI.QI f) :
    RelInj R (Ideal.span ({f} : Set R)) (Ideal.span ({f} : Set R)) := by
  set M := Ideal.span ({f} : Set R) with hMdef
  intro K g
  let K' : Ideal R := K.map M.subtype
  let e : K ≃ₗ[R] K' := Submodule.equivMapOfInjective M.subtype Subtype.val_injective K
  let φ : K' →ₗ[R] R := M.subtype ∘ₗ g ∘ₗ e.symm.toLinearMap
  have hK' : ∀ k ∈ K', k * f = k := by
    rintro _ ⟨k, -, rfl⟩
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp k.property
  obtain ⟨c, hc⟩ := hQI K' hK' φ fun k => (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp (g _).property
  let hM : M →ₗ[R] M := (LinearMap.toSpanSingleton R R (c * f)).restrict (p := M) (q := M)
    fun y _ => by
      rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
  refine ⟨hM, fun k => Subtype.ext ?_⟩
  have h1 := hc (k : M) ⟨k, k.property, rfl⟩
  have h2 : φ ⟨(k : M), ⟨k, k.property, rfl⟩⟩ = ((g k : M) : R) := by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
    rw [show (⟨(k : M), ⟨k, k.property, rfl⟩⟩ : K') = e k from rfl, LinearEquiv.symm_apply_apply]
  rw [h2] at h1
  change ((k : M) : R) * (c * f) = ((g k : M) : R)
  rw [← mul_assoc, ← h1, (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp (g k).property]

/-- **Step 4.**  If `R f` is quasi-injective and `1 = ∑ aᵢ f bᵢ`, then `R` satisfies Baer's
criterion on the left. -/
theorem baer_of_full {f : R} (hf : IsIdempotentElem f) (hQI : FIPrimeSDI.QI f) {ι : Type}
    [Fintype ι] (a b : ι → R) (h1 : ∑ i, a i * f * b i = 1) : Module.Baer R R := by
  set M := Ideal.span ({f} : Set R) with hMdef
  have hmem : ∀ x : R, x * f ∈ M := fun x =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
  -- `R ↪ (R f)^ι`
  let σ : R →ₗ[R] (ι → M) :=
    LinearMap.pi fun i => (LinearMap.toSpanSingleton R R (a i * f)).codRestrict M fun y => by
      rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← mul_assoc]; exact hmem _
  have hσ : Function.Injective σ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro r hr
    rw [LinearMap.mem_ker] at hr
    have hi : ∀ i, r * (a i * f) = 0 := fun i => congrArg Subtype.val (congrFun hr i)
    calc r = r * ∑ i, a i * f * b i := by rw [h1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show r * (a i * f * b i) = r * (a i * f) * b i by noncomm_ring, hi, zero_mul]
  have hrel : RelInj R M R :=
    relInj_of_injective σ hσ (relInj_pi (relInj_span_of_QI hf hQI) ι)
  intro I g
  have hgi : ∀ i, ∃ h : R →ₗ[R] M, ∀ y : I, h y = ⟨g y * a i * f, hmem _⟩ := by
    intro i
    let gi : I →ₗ[R] M :=
      ((LinearMap.toSpanSingleton R R (a i * f)).codRestrict M fun y => by
        rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← mul_assoc]; exact hmem _) ∘ₗ g
    obtain ⟨h, hh⟩ := hrel I gi
    refine ⟨h, fun y => ?_⟩
    rw [hh]
    exact Subtype.ext (by simp [gi, mul_assoc])
  choose h hh using hgi
  refine ⟨LinearMap.toSpanSingleton R R (∑ i, ((h i 1 : M) : R) * b i), fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ i, x * (((h i 1 : M) : R) * b i) = ∑ i, ((h i x : M) : R) * b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc]
        congr 1
        conv_rhs => rw [show x = x • (1 : R) by simp, map_smul]
        rfl
    _ = ∑ i, g ⟨x, hx⟩ * a i * f * b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hh i ⟨x, hx⟩
        simp only at this
        rw [this]
    _ = g ⟨x, hx⟩ * ∑ i, a i * f * b i := by
        rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = g ⟨x, hx⟩ := by rw [h1, mul_one]

/-- In a simple ring every nonzero element is full: `1 = ∑ aᵢ f bᵢ` for a finite family. -/
theorem exists_full [IsSimpleRing R] {f : R} (hf0 : f ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → R), ∑ i, a i * f * b i = 1 := by
  let S : Set R := {x | ∃ (ι : Type) (_ : Fintype ι) (a b : ι → R), ∑ i, a i * f * b i = x}
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' S
    ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, by simp⟩
    (by
      rintro x y ⟨ι, _, a, b, rfl⟩ ⟨κ, _, c, d, rfl⟩
      exact ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, by simp [Fintype.sum_sum_type]⟩)
    (by
      rintro x ⟨ι, _, a, b, rfl⟩
      exact ⟨ι, inferInstance, fun i => -a i, b, by simp [Finset.sum_neg_distrib]⟩)
    (by
      rintro r x ⟨ι, _, a, b, rfl⟩
      exact ⟨ι, inferInstance, fun i => r * a i, b, by simp [Finset.mul_sum, mul_assoc]⟩)
    (by
      rintro x r ⟨ι, _, a, b, rfl⟩
      exact ⟨ι, inferInstance, a, fun i => b i * r, by simp [Finset.sum_mul, mul_assoc]⟩)
  have hfJ : f ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, by simp⟩
  have h1 : (1 : R) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hf0 hfJ
  rw [TwoSidedIdeal.mem_mk'] at h1
  exact h1

/-- **Uniform case.**  If every nonzero element has a right inverse, `R` satisfies Baer's
criterion (it is a division ring). -/
theorem baer_of_forall_mul_eq_one [Nontrivial R] (h : ∀ a : R, a ≠ 0 → ∃ c, a * c = 1) :
    Module.Baer R R := by
  intro I g
  by_cases hI : ∃ a ∈ I, a ≠ 0
  · obtain ⟨a, haI, ha0⟩ := hI
    obtain ⟨c, hc⟩ := h a ha0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact zero_ne_one hc
    obtain ⟨d, hd⟩ := h c hc0
    have had : a = d := by
      calc a = a * (c * d) := by rw [hd, mul_one]
        _ = d := by rw [← mul_assoc, hc, one_mul]
    have h1I : (1 : R) ∈ I := by
      have : c * a = 1 := by rw [had, hd]
      rw [← this]
      exact I.mul_mem_left c haI
    refine ⟨LinearMap.toSpanSingleton R R (g ⟨1, h1I⟩), fun x hx => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, ← map_smul]
    congr 1
    exact Subtype.ext (by simp)
  · push Not at hI
    refine ⟨0, fun x hx => ?_⟩
    rw [show (⟨x, hx⟩ : I) = 0 from Subtype.ext (hI x hx), map_zero, LinearMap.zero_apply]

/-- **Main theorem (left-handed).**  A simple left FI-injective ring is left self-injective. -/
theorem injective_of_isSimpleRing [IsSimpleRing R] (hfi : P_108.left R) :
    Module.Injective R R := by
  have hprime := T_214Aux.prime_of_isSimpleRing (R := R)
  have hns := isLeftNonsingular_of_isSimpleRing R
  refine Module.Baer.injective ?_
  by_cases hu : ∀ A B : Ideal R, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥
  · exact baer_of_forall_mul_eq_one fun a ha =>
      FIPrimeSDI.exists_mul_eq_one_of_uniform hns hfi hu ha
  push Not at hu
  obtain ⟨A, B, hA, hB, hAB⟩ := hu
  obtain ⟨p, hp, hp0, hp1⟩ := FIPrimeSDI.exists_idem_of_not_uniform hns hfi hA hB hAB
  obtain ⟨f, x, z, hf, hf0, hfp, hxp, hxz⟩ :=
    FIPrimeSDI.exists_corner_data hprime hns hfi hp hp0 hp1
  obtain ⟨ι, _, a, b, h1⟩ := exists_full hf0
  exact baer_of_full hf (fun K hK φ hφ => FIPrimeSDI.exists_mul_of_corner hfi hp hfp hxp hxz hK φ hφ)
    a b h1

end FISimpleSI

end DartLean
