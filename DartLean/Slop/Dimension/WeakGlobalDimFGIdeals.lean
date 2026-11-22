module

public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import DartLean.Slop.Dimension.WeakGlobalDimLocalization
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

@[expose] public section

/-!
# Weak global dimension is detected by finitely generated (right) ideals

**`weakGlobalDim_le_of_fg`**: if `pd (R/I) ≤ n` for every finitely generated right ideal `I` of
`R` (an ideal of `Rᵐᵒᵖ`), then `weakGlobalDim R ≤ n`; `weakGlobalDim_le_of_fg_comm` is the
commutative form.  (Classically `wgd R = sup fd(R/I)` over f.g. `I`, via `Tor` commuting with
direct limits; here there is no `Tor`.)

The route, via character modules `M⁺ = Hom_ℤ(M, ℚ/ℤ)` (`RightDual`):

* `isFlat_of_baer_fg` — **Lambek's converse, f.g. form**: if every right-linear map from a
  *finitely generated* right ideal to `M⁺` extends to `R`, then `M` is flat (equational
  criterion).  A relation `∑ fᵢ xᵢ = 0` is trivial iff `x` lies in the subgroup `H ⊆ Mˡ` spanned
  by the tuples `(aᵢ y)ᵢ` with `∑ fᵢ aᵢ = 0`; a character `χ` of `Mˡ` killing `H` defines a map
  `∑ fᵢ R → M⁺`, `∑ fᵢ aᵢ ↦ ∑ χᵢ aᵢ`, whose extension `r ↦ ξ r` gives `χᵢ = ξ fᵢ`, so
  `χ x = ξ(∑ fᵢ xᵢ) = 0`.
* `exists_extend_of_ext_one` — `Ext¹(S/I, Q) = 0` gives the extension property for `I → Q`.
* `hasFlatDimensionLT_of_ext` — dimension shifting along a free presentation
  `0 → K → F → M → 0`, whose dual `0 → M⁺ → F⁺ → K⁺ → 0` has `F⁺` injective (Lambek):
  `Ext^{k+1}(S/I, M⁺) = 0` for all f.g. `I` ⟹ `fd M ≤ k`.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace DartLean

namespace WeakGlobalDimFG

open RightDual

section Flat

variable {R : Type u} [Ring R]

/-- The subgroup of `Mˡ` spanned by the "trivial" tuples `(aᵢ • y)ᵢ` with `∑ fᵢ aᵢ = 0`. -/
def trivSubgroup {M : Type u} [AddCommGroup M] [Module R M] {l : ℕ} (f : Fin l → R) :
    AddSubgroup (Fin l → M) :=
  AddSubgroup.closure {v | ∃ (a : Fin l → R) (y : M), ∑ i, f i * a i = 0 ∧ v = fun i ↦ a i • y}

theorem isTrivialRelation_of_mem {M : Type u} [AddCommGroup M] [Module R M] {l : ℕ}
    {f : Fin l → R} {x : Fin l → M} (hx : x ∈ trivSubgroup f) : IsTrivialRelation f x := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨a, y, ha, rfl⟩ := hv
    exact isTrivialRelation_of_fintype (κ := Unit) (fun i _ ↦ a i) (fun _ ↦ y)
      (fun i ↦ by simp) (fun _ ↦ ha)
  | zero =>
    exact ⟨0, fun _ j ↦ j.elim0, Fin.elim0, fun i ↦ by simp, fun j ↦ j.elim0⟩
  | add v w _ _ hv hw =>
    obtain ⟨k, a, y, hya, ha⟩ := hv
    obtain ⟨k', a', y', hya', ha'⟩ := hw
    refine isTrivialRelation_of_fintype (κ := Fin k ⊕ Fin k')
      (fun i ↦ Sum.elim (a i) (a' i)) (Sum.elim y y') (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [Fintype.sum_sum_type]
      simp [hya i, hya' i]
    · rcases j with j | j
      · exact ha j
      · exact ha' j
  | neg v _ hv =>
    obtain ⟨k, a, y, hya, ha⟩ := hv
    refine ⟨k, fun i j ↦ -a i j, y, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [hya i, Finset.sum_neg_distrib]
    · simp [mul_neg, Finset.sum_neg_distrib, ha j]

/-- **Lambek's converse, finitely generated form.**  If every right-linear map from a finitely
generated right ideal of `R` (an ideal of `Rᵐᵒᵖ`) to `M⁺` extends to `R`, then `M` is flat. -/
theorem isFlat_of_baer_fg {M : Type u} [AddCommGroup M] [Module R M]
    (h : ∀ I : Ideal Rᵐᵒᵖ, I.FG → ∀ g : I →ₗ[Rᵐᵒᵖ] RightDual R M,
      ∃ G : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] RightDual R M, ∀ (x : Rᵐᵒᵖ) (hx : x ∈ I), G x = g ⟨x, hx⟩) :
    IsFlat R M := by
  classical
  intro l f x hx
  refine isTrivialRelation_of_mem (by_contra fun hxH ↦ ?_)
  set H := trivSubgroup (M := M) f
  have hne : (QuotientAddGroup.mk x : (Fin l → M) ⧸ H) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  -- `χ : Mˡ → ℚ/ℤ` killing `H`, and its components `χᵢ ∈ M⁺`.
  let χ : (Fin l → M) →+ AddCircle (1 : ℚ) := c.comp (QuotientAddGroup.mk' H)
  have hχH : ∀ v ∈ H, χ v = 0 := fun v hv ↦ by
    change c (QuotientAddGroup.mk v) = 0
    rw [(QuotientAddGroup.eq_zero_iff v).mpr hv, map_zero]
  let χi : Fin l → RightDual R M := fun i ↦ ofHom (χ.comp (AddMonoidHom.single (fun _ : Fin l ↦ M) i))
  have hχsum : ∀ v : Fin l → M, χ v = ∑ i, χi i (v i) := fun v ↦ by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    rfl
  -- The right ideal `I = ∑ fᵢ R`, as the range of `π`.
  let π : (Fin l → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun a ↦ ∑ i, a i * MulOpposite.op (f i)
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ by simp [Finset.mul_sum, mul_assoc] }
  let Φ : (Fin l → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] RightDual R M :=
    { toFun := fun a ↦ ∑ i, a i • χi i
      map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker π ≤ LinearMap.ker Φ := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    have ha' : ∑ i, f i * (a i).unop = 0 := by
      have := congrArg MulOpposite.unop ha
      simpa [π, Finset.unop_sum] using this
    refine RightDual.ext fun m ↦ ?_
    have hmem : (fun i ↦ (a i).unop • m) ∈ H :=
      AddSubgroup.subset_closure ⟨fun i ↦ (a i).unop, m, ha', rfl⟩
    have := hχH _ hmem
    rw [hχsum] at this
    simpa [Φ, RightDual.sum_apply] using this
  let I : Ideal Rᵐᵒᵖ := LinearMap.range π
  have hI : I.FG := by
    change (LinearMap.range π).FG
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map π
  let g : I →ₗ[Rᵐᵒᵖ] RightDual R M :=
    ((LinearMap.ker π).liftQ Φ hker).comp π.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ a, g ⟨π a, LinearMap.mem_range_self π a⟩ = Φ a := fun a ↦ by
    change (LinearMap.ker π).liftQ Φ hker
      (π.quotKerEquivRange.symm ⟨π a, LinearMap.mem_range_self π a⟩) = Φ a
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
  obtain ⟨G, hG⟩ := h I hI g
  -- `χᵢ = ξ ∘ fᵢ` with `ξ = G 1`.
  have hχi : ∀ i m, χi i m = G 1 (f i • m) := fun i m ↦ by
    have h1 : π (Pi.single i 1) = MulOpposite.op (f i) := by
      simp [π, Pi.single_apply]
    have h2 := hG (MulOpposite.op (f i)) ⟨Pi.single i 1, h1⟩
    have h3 : g ⟨MulOpposite.op (f i), ⟨Pi.single i 1, h1⟩⟩ = χi i := by
      have := hg (Pi.single i 1)
      simp only [h1] at this
      rw [this]
      simp [Φ, Pi.single_apply]
    rw [h3] at h2
    rw [← h2, show MulOpposite.op (f i) = MulOpposite.op (f i) • (1 : Rᵐᵒᵖ) by simp, map_smul,
      RightDual.smul_apply, MulOpposite.unop_op]
  apply hc
  change χ x = 0
  rw [hχsum]
  simp_rw [hχi, ← map_sum, hx, map_zero]

end Flat

section Ext

variable {S : Type u} [Ring S]

/-- **`Ext¹(S/I, Q) = 0` gives the extension property** for maps `I → Q`. -/
theorem exists_extend_of_ext_one (Q : ModuleCat.{u} S) (I : Ideal S)
    (h : ∀ e : Abelian.Ext.{u} (ModuleCat.of S (S ⧸ I)) Q 1, e = 0) (g : I →ₗ[S] Q) :
    ∃ G : S →ₗ[S] Q, ∀ (x : S) (hx : x ∈ I), G x = g ⟨x, hx⟩ := by
  have hT := idealShortComplex_shortExact I
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hT Q
    (Abelian.Ext.mk₀ (ModuleCat.ofHom g : ModuleCat.of S I ⟶ Q)) (by omega) (h _)
  refine ⟨(Abelian.Ext.homEquiv₀ x₂).hom, fun x hx ↦ ?_⟩
  have key : (idealShortComplex I).f ≫ Abelian.Ext.homEquiv₀ x₂ = ModuleCat.ofHom g := by
    apply (Abelian.Ext.mk₀_bijective _ _).1
    rw [← Abelian.Ext.mk₀_comp_mk₀, ← hx₂]
    congr 1
    exact Abelian.Ext.mk₀_homEquiv₀_apply x₂
  exact congrArg (fun φ : ModuleCat.of S I ⟶ Q ↦ φ.hom ⟨x, hx⟩) key

end Ext

section Shift

variable {R : Type u} [Ring R]

/-- **Dimension shifting**: if `Ext^{k+1}(R/I, M⁺) = 0` for every finitely generated right
ideal `I`, then `fd M < k + 1`. -/
theorem hasFlatDimensionLT_of_ext (k : ℕ) :
    ∀ M : ModuleCat.{u} R, (∀ I : Ideal Rᵐᵒᵖ, I.FG →
      ∀ e : Abelian.Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ I)) (ModuleCat.of Rᵐᵒᵖ (RightDual R M))
        (k + 1), e = 0) → HasFlatDimensionLT (k + 1) M := by
  induction k with
  | zero =>
    intro M h
    exact (hasFlatDimensionLT_one_iff' M).mpr
      (isFlat_of_baer_fg fun I hI g ↦
        exists_extend_of_ext_one (ModuleCat.of Rᵐᵒᵖ (RightDual R M)) I (h I hI) g)
  | succ k ih =>
    intro M h
    let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective R M
    have hex : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
    have hS := dualShortComplex_shortExact (R := R) (K := LinearMap.ker π) (F := M →₀ R) (X := M)
      (LinearMap.ker π).subtype π (fun x ↦ LinearMap.mem_ker.mp x.property)
      (Submodule.injective_subtype _) hex hπ
    have : Injective (ModuleCat.of Rᵐᵒᵖ (RightDual R (M →₀ R))) := by
      have : Module.Injective Rᵐᵒᵖ (RightDual R (M →₀ R)) :=
        (baer_rightDual_of_isFlat (isFlat_finsupp (R := R) M)).injective
      exact Module.injective_object_of_injective_module Rᵐᵒᵖ _
    have : Injective (dualShortComplex (R := R) (K := LinearMap.ker π) (F := M →₀ R) (X := M)
        (LinearMap.ker π).subtype π
        (fun x ↦ LinearMap.mem_ker.mp x.property)).X₂ := this
    have hK : HasFlatDimensionLT (k + 1) (ModuleCat.of R (LinearMap.ker π)) := by
      refine ih _ fun I hI e ↦ ?_
      obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ I)) hS e (by omega) (h I hI _)
      rw [← hx₂, Abelian.Ext.eq_zero_of_injective x₂, Abelian.Ext.zero_comp]
      rfl
    exact (hasFlatDimensionLT_succ_iff_ker (k + 1) M).mpr
      ⟨ModuleCat.of R (M →₀ R), ModuleCat.ofHom π, isFlat_finsupp M, hπ, hK⟩

/-- **Weak global dimension from finitely generated right ideals**: if `pd (R/I) < n + 1` for
every finitely generated right ideal `I` (an ideal of `Rᵐᵒᵖ`), then `weakGlobalDim R ≤ n`. -/
theorem weakGlobalDim_le_of_fg (n : ℕ)
    (h : ∀ I : Ideal Rᵐᵒᵖ, I.FG →
      HasProjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ I)) (n + 1)) :
    weakGlobalDim R ≤ n := by
  rw [weakGlobalDim_le_natCast_iff]
  intro M
  refine hasFlatDimensionLT_of_ext n M fun I hI e ↦ ?_
  have := h I hI
  exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl

end Shift

section Comm

variable {R : Type u} [CommRing R]

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- **Commutative form of `weakGlobalDim_le_of_fg`**: if `pd (R/I) < n + 1` for every
finitely generated ideal `I`, then `weakGlobalDim R ≤ n`. -/
theorem weakGlobalDim_le_of_fg_comm (n : ℕ)
    (h : ∀ I : Ideal R, I.FG → HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ I)) (n + 1)) :
    weakGlobalDim R ≤ n := by
  refine weakGlobalDim_le_of_fg n fun J hJ ↦ ?_
  let e : R ≃+* Rᵐᵒᵖ := RingEquiv.toOpposite R
  let I : Ideal R := J.comap e
  have hIJ : I.map e = J := Ideal.map_comap_of_surjective _ e.surjective J
  have hI : I.FG := by
    rw [show I = J.map e.symm from (Ideal.map_symm e).symm]
    exact Ideal.FG.map hJ (e.symm : Rᵐᵒᵖ →+* R)
  have hmap : Submodule.map (e.toSemilinearEquiv : R →ₛₗ[(e : R →+* Rᵐᵒᵖ)] Rᵐᵒᵖ)
      (I : Submodule R R) = (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, by simp⟩
      change e.symm x ∈ J.comap e
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
      exact hx
  let e' : (ModuleCat.of R (R ⧸ I)) ≃ₛₗ[RingHomClass.toRingHom e]
      (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) :=
    Submodule.Quotient.equiv (I : Submodule R R) (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) e.toSemilinearEquiv hmap
  have := h I hI
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e e' n

end Comm

end WeakGlobalDimFG

end DartLean
