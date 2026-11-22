module

public import DartLean.Slop.Dimension.WeakGlobalDimFGIdeals

@[expose] public section

/-!
# Weak global dimension is left–right symmetric

**`weakGlobalDim_op_eq_weakGlobalDim`**: for an arbitrary ring `R`,
`weakGlobalDim Rᵐᵒᵖ = weakGlobalDim R`, i.e. the supremum of the flat dimensions of the right
modules equals that of the left modules (Lam, *Lectures on Modules and Rings*, Springer GTM 189,
1999, (5.59) and the remark after it, where the symmetry is read off from `Tor` balance).
Consequently `weakGlobalDim R ≤ globalDimension Rᵐᵒᵖ`
(`weakGlobalDim_le_globalDimension_op`).

There is no `Tor` here; the proof uses character modules `M⁺ = Hom_ℤ(M, ℚ/ℤ)` (`RightDual`):

* `exists_lift_of_isFlat` — for a flat right module `N`, every right-linear `N → K⁺` lifts along
  `F⁺ → K⁺` for any injection `K ↪ F` of left modules (the dual `N⁺` of `N` is an injective left
  module by Lambek, `baer_rightDual_of_isFlat`, transported along `R ≃ Rᵐᵒᵖᵐᵒᵖ`).
* `ext_rightDual_eq_zero_of_isFlat` — hence `Ext^{j+1}(N, M⁺) = 0` for flat right `N` and every
  left `M` (dimension shifting in `M` along a free presentation, whose dual has `F⁺` injective).
* `ext_rightDual_eq_zero_of_hasFlatDimensionLT` — dimension shifting in `N`: `fd N < k + 1`
  gives `Ext^{k+1}(N, M⁺) = 0`.
* Combined with `WeakGlobalDimFG.hasFlatDimensionLT_of_ext` this gives `wgd R ≤ wgd Rᵐᵒᵖ`;
  the reverse inequality is the same statement for `Rᵐᵒᵖ` plus ring-isomorphism invariance of the
  weak global dimension (`weakGlobalDim_eq_of_ringEquiv`, for `R ≃ Rᵐᵒᵖᵐᵒᵖ`).
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace DartLean

namespace WeakGlobalDimSymm

open RightDual

/-! ### Ring-isomorphism invariance of flat and weak global dimension -/

section Iso

variable {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B)

include e in
/-- Flatness transfers along a semilinear additive equivalence over a ring isomorphism. -/
theorem isFlat_of_semilinear {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module B N] (σ : M ≃+ N) (hσ : ∀ (a : A) (m : M), σ (a • m) = e a • σ m)
    (hN : IsFlat B N) : IsFlat A M := by
  intro l f x hx
  have hx' : ∑ i, e (f i) • σ (x i) = 0 := by
    have : σ (∑ i, f i • x i) = 0 := by rw [hx, map_zero]
    simpa [map_sum, hσ] using this
  obtain ⟨k, a, y, hxa, ha⟩ := hN hx'
  refine ⟨k, fun i j ↦ e.symm (a i j), fun j ↦ σ.symm (y j), fun i ↦ ?_, fun j ↦ ?_⟩
  · apply σ.injective
    rw [show σ (x i) = _ from hxa i, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hσ, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  · apply e.injective
    simpa [map_sum, map_mul] using ha j

/-- Flat dimension bounds transfer along a semilinear additive equivalence over a ring
isomorphism. -/
theorem hasFlatDimensionLT_of_semilinear (n : ℕ) :
    ∀ (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) (σ : M ≃+ N),
      (∀ (a : A) (m : M), σ (a • m) = e a • σ m) →
      HasFlatDimensionLT n N → HasFlatDimensionLT n M := by
  induction n with
  | zero =>
    intro M N σ _ h
    have : Subsingleton N := ModuleCat.isZero_iff_subsingleton.mp h
    have : Subsingleton M := σ.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  | succ n ih =>
    intro M N σ hσ h
    obtain ⟨F, f, hF, hf, hk⟩ := (hasFlatDimensionLT_succ_iff_ker n N).mp h
    let : Module A F := Module.compHom F e.toRingHom
    let g : F →ₗ[A] M :=
      { toFun := fun x ↦ σ.symm (f.hom x)
        map_add' := fun x y ↦ by simp
        map_smul' := fun a x ↦ by
          apply σ.injective
          rw [hσ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
          exact f.hom.map_smul (e a) x }
    have hg : ∀ x, g x = 0 ↔ f.hom x = 0 := fun x ↦ by
      change σ.symm (f.hom x) = 0 ↔ _
      rw [AddEquiv.map_eq_zero_iff]
    refine (hasFlatDimensionLT_succ_iff_ker n M).mpr
      ⟨ModuleCat.of A F, ModuleCat.ofHom g,
        isFlat_of_semilinear e (AddEquiv.refl F) (fun _ _ ↦ rfl) hF, fun m ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hf (σ m)
      exact ⟨x, by change σ.symm (f.hom x) = m; rw [hx, AddEquiv.symm_apply_apply]⟩
    · let τ : (ModuleCat.of A (LinearMap.ker (ModuleCat.ofHom g).hom)) ≃+
          (ModuleCat.of B (LinearMap.ker f.hom)) :=
        { toFun := fun x ↦ ⟨x.val, (hg x.val).mp x.property⟩
          invFun := fun y ↦ ⟨y.val, (hg y.val).mpr y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      exact ih _ _ τ (fun _ _ ↦ rfl) hk

theorem flatDimension_le_of_semilinear (M : ModuleCat.{u} A) (N : ModuleCat.{u} B)
    (σ : M ≃+ N) (hσ : ∀ (a : A) (m : M), σ (a • m) = e a • σ m) :
    flatDimension M ≤ flatDimension N :=
  sInf_le_sInf fun _ hd i hi ↦ hasFlatDimensionLT_of_semilinear e i M N σ hσ (hd i hi)

theorem weakGlobalDim_le_of_ringEquiv (e : A ≃+* B) : weakGlobalDim A ≤ weakGlobalDim B :=
  iSup_le fun M ↦ by
    let : Module B M := Module.compHom M e.symm.toRingHom
    refine (flatDimension_le_of_semilinear e M (ModuleCat.of B M) (AddEquiv.refl _)
      fun a m ↦ ?_).trans (le_iSup (fun N : ModuleCat.{u} B ↦ flatDimension N) _)
    change a • m = e.symm (e a) • m
    rw [RingEquiv.symm_apply_apply]

end Iso

/-- **Weak global dimension is a ring-isomorphism invariant.** -/
theorem weakGlobalDim_eq_of_ringEquiv {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B) :
    weakGlobalDim A = weakGlobalDim B :=
  le_antisymm (weakGlobalDim_le_of_ringEquiv e) (weakGlobalDim_le_of_ringEquiv e.symm)

/-! ### Duals of left modules are `Ext`-orthogonal to right modules of small flat dimension -/

section Symm

variable {S : Type u} [Ring S]

/-- **Lifting into a dual along a flat right module.**  If `N` is a flat right module and
`i : K ↪ F` is an injection of left modules, every right-linear `φ : N → K⁺` lifts to
`ψ : N → F⁺` with `i⁺ ∘ ψ = φ`.  (The pair `φ` is a balanced map `N × K → ℚ/ℤ`, i.e. a left-linear
`K → N⁺`; `N⁺` is injective by Lambek.) -/
theorem exists_lift_of_isFlat {N : Type u} [AddCommGroup N] [Module Sᵐᵒᵖ N]
    (hN : IsFlat Sᵐᵒᵖ N) {K F : Type u} [AddCommGroup K] [Module S K] [AddCommGroup F]
    [Module S F] (i : K →ₗ[S] F) (hi : Function.Injective i)
    (φ : N →ₗ[Sᵐᵒᵖ] RightDual S K) :
    ∃ ψ : N →ₗ[Sᵐᵒᵖ] RightDual S F, (dualMap i).comp ψ = φ := by
  have hQ := baer_rightDual_of_isFlat hN
  let ε : Sᵐᵒᵖᵐᵒᵖ →+* S := (RingEquiv.opOp S).symm.toRingHom
  let : Module Sᵐᵒᵖᵐᵒᵖ K := Module.compHom K ε
  let : Module Sᵐᵒᵖᵐᵒᵖ F := Module.compHom F ε
  let i' : K →ₗ[Sᵐᵒᵖᵐᵒᵖ] F :=
    { toFun := i
      map_add' := i.map_add
      map_smul' := fun r k ↦ i.map_smul (ε r) k }
  let g : K →ₗ[Sᵐᵒᵖᵐᵒᵖ] RightDual Sᵐᵒᵖ N :=
    { toFun := fun k ↦ RightDual.ofHom
        { toFun := fun n ↦ φ n k
          map_zero' := by simp
          map_add' := fun n n' ↦ by simp }
      map_add' := fun k k' ↦ by ext n; simp
      map_smul' := fun r k ↦ by
        ext n
        change φ n (ε r • k) = φ (r.unop • n) k
        rw [φ.map_smul, RightDual.smul_apply]
        rfl }
  obtain ⟨G, hG⟩ := hQ.extension_property i' hi g
  let ψ : N →ₗ[Sᵐᵒᵖ] RightDual S F :=
    { toFun := fun n ↦ RightDual.ofHom
        { toFun := fun x ↦ G x n
          map_zero' := by simp
          map_add' := fun x x' ↦ by simp }
      map_add' := fun n n' ↦ by ext x; simp
      map_smul' := fun s n ↦ by
        ext x
        change G x (s • n) = G (s.unop • x) n
        have : (s.unop • x : F) = (MulOpposite.op s : Sᵐᵒᵖᵐᵒᵖ) • x := rfl
        rw [this, G.map_smul, RightDual.smul_apply]
        rfl }
  refine ⟨ψ, LinearMap.ext fun n ↦ RightDual.ext fun k ↦ ?_⟩
  change G (i' k) n = φ n k
  rw [← LinearMap.comp_apply, hG]
  rfl

/-- The dual short exact sequence `0 → M⁺ → (M →₀ S)⁺ → (ker π)⁺ → 0` of the canonical free
presentation of `M`. -/
noncomputable abbrev presDual (M : ModuleCat.{u} S) : ShortComplex (ModuleCat.{u} Sᵐᵒᵖ) :=
  dualShortComplex (R := S) (K := LinearMap.ker (Finsupp.linearCombination S (id : M → M)))
    (F := M →₀ S) (X := M) (LinearMap.ker (Finsupp.linearCombination S (id : M → M))).subtype
    (Finsupp.linearCombination S id) (fun x ↦ LinearMap.mem_ker.mp x.property)

theorem presDual_shortExact (M : ModuleCat.{u} S) : (presDual M).ShortExact :=
  dualShortComplex_shortExact (R := S) (K := LinearMap.ker (Finsupp.linearCombination S (id : M → M)))
    (F := M →₀ S) (X := M) _ _ _ (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map _) (Finsupp.linearCombination_id_surjective S M)

instance presDual_injective_X₂ (M : ModuleCat.{u} S) : Injective (presDual M).X₂ := by
  change Injective (ModuleCat.of Sᵐᵒᵖ (RightDual S (M →₀ S)))
  have : Module.Injective Sᵐᵒᵖ (RightDual S (M →₀ S)) :=
    (baer_rightDual_of_isFlat (isFlat_finsupp (R := S) M)).injective
  exact Module.injective_object_of_injective_module Sᵐᵒᵖ _

/-- **`Ext¹(N, M⁺) = 0` for a flat right module `N` and any left module `M`.** -/
theorem ext_one_rightDual_eq_zero_of_isFlat {N : ModuleCat.{u} Sᵐᵒᵖ} (hN : IsFlat Sᵐᵒᵖ N)
    (M : ModuleCat.{u} S)
    (x : Abelian.Ext.{u} N (ModuleCat.of Sᵐᵒᵖ (RightDual S M)) 1) : x = 0 := by
  have hS := presDual_shortExact M
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ N hS x
    (Abelian.Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨ψ, hψ⟩ := exists_lift_of_isFlat hN _ (Submodule.injective_subtype _)
    (Abelian.Ext.homEquiv₀ x₃).hom
  let ψ' : N ⟶ (presDual M).X₂ := ModuleCat.ofHom ψ
  have h3 : Abelian.Ext.homEquiv₀ x₃ = ψ' ≫ (presDual M).g := by
    ext1
    exact hψ.symm
  have h4 : x₃ = (Abelian.Ext.mk₀ ψ').comp (Abelian.Ext.mk₀ (presDual M).g) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, ← h3, Abelian.Ext.mk₀_homEquiv₀_apply]
  rw [← hx₃, h4, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
    Abelian.Ext.comp_zero]
  rfl

/-- **`Ext^{j+1}(N, M⁺) = 0` for a flat right module `N` and any left module `M`.** -/
theorem ext_rightDual_eq_zero_of_isFlat (j : ℕ) :
    ∀ {N : ModuleCat.{u} Sᵐᵒᵖ}, IsFlat Sᵐᵒᵖ N → ∀ (M : ModuleCat.{u} S)
      (x : Abelian.Ext.{u} N (ModuleCat.of Sᵐᵒᵖ (RightDual S M)) (j + 1)), x = 0 := by
  induction j with
  | zero => exact fun hN M x ↦ ext_one_rightDual_eq_zero_of_isFlat hN M x
  | succ j ih =>
    intro N hN M x
    have hS := presDual_shortExact M
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ N hS x
      (Abelian.Ext.eq_zero_of_injective _) rfl
    have h0 : x₃ = 0 := ih hN (ModuleCat.of S _) x₃
    rw [← hx₃, h0, Abelian.Ext.zero_comp]
    rfl

/-- **Dimension shifting in the first variable**: `fd N < k + 1` gives `Ext^{k+1}(N, M⁺) = 0`
for every left module `M`. -/
theorem ext_rightDual_eq_zero_of_hasFlatDimensionLT (k : ℕ) :
    ∀ (N : ModuleCat.{u} Sᵐᵒᵖ), HasFlatDimensionLT (k + 1) N → ∀ (M : ModuleCat.{u} S)
      (x : Abelian.Ext.{u} N (ModuleCat.of Sᵐᵒᵖ (RightDual S M)) (k + 1)), x = 0 := by
  induction k with
  | zero =>
    intro N hN M x
    exact ext_one_rightDual_eq_zero_of_isFlat ((hasFlatDimensionLT_one_iff' N).mp hN) M x
  | succ k ih =>
    intro N hN M x
    obtain ⟨F, f, hF, hf, hK⟩ := (hasFlatDimensionLT_succ_iff_ker (k + 1) N).mp hN
    let T : ShortComplex (ModuleCat.{u} Sᵐᵒᵖ) :=
      { X₁ := ModuleCat.of Sᵐᵒᵖ (LinearMap.ker f.hom)
        X₂ := F
        X₃ := N
        f := ModuleCat.ofHom (LinearMap.ker f.hom).subtype
        g := f
        zero := by ext x; exact LinearMap.mem_ker.mp x.property }
    have hT : T.ShortExact := ModuleCat.shortComplex_shortExact _
      (LinearMap.exact_subtype_ker_map f.hom) (Submodule.injective_subtype _) hf
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hT _ x
      (ext_rightDual_eq_zero_of_isFlat (k + 1) hF M _) (show 1 + (k + 1) = k + 1 + 1 by omega)
    rw [← hx₁, ih _ hK M x₁, Abelian.Ext.comp_zero]

/-- **`wgd Sᵐᵒᵖ ≤ n` implies `wgd S ≤ n`.** -/
theorem weakGlobalDim_le_of_op_le (n : ℕ) (h : weakGlobalDim Sᵐᵒᵖ ≤ n) :
    weakGlobalDim S ≤ n := by
  rw [weakGlobalDim_le_natCast_iff] at h ⊢
  exact fun M ↦ WeakGlobalDimFG.hasFlatDimensionLT_of_ext n M fun _ _ e ↦
    ext_rightDual_eq_zero_of_hasFlatDimensionLT n _ (h _) M e

theorem weakGlobalDim_eq_bot_of_subsingleton [Subsingleton S] : weakGlobalDim S = ⊥ :=
  iSup_eq_bot.mpr fun M ↦ by
    have : Subsingleton M := Module.subsingleton S M
    exact (flatDimension_eq_bot_iff M).mpr (ModuleCat.isZero_of_subsingleton _)

theorem subsingleton_of_weakGlobalDim_eq_bot (h : weakGlobalDim S = ⊥) : Subsingleton S := by
  have h0 : flatDimension (ModuleCat.of S S) = ⊥ :=
    le_bot_iff.mp (h ▸ le_iSup (fun M : ModuleCat.{u} S ↦ flatDimension M) _)
  exact ModuleCat.isZero_iff_subsingleton.mp ((flatDimension_eq_bot_iff _).mp h0)

theorem weakGlobalDim_le_weakGlobalDim_op : weakGlobalDim S ≤ weakGlobalDim Sᵐᵒᵖ := by
  refine le_of_forall_natCast_le_withBot (fun h ↦ ?_) (fun n hn ↦ weakGlobalDim_le_of_op_le n hn)
  have : Subsingleton Sᵐᵒᵖ := subsingleton_of_weakGlobalDim_eq_bot h
  have : Subsingleton S := MulOpposite.opEquiv.subsingleton
  exact weakGlobalDim_eq_bot_of_subsingleton

end Symm

end WeakGlobalDimSymm

open WeakGlobalDimSymm in
/-- **Weak global dimension is left–right symmetric** for an arbitrary ring (Lam, *Lectures on
Modules and Rings*, (5.59) ff.): `w.gl.dim Rᵐᵒᵖ = w.gl.dim R`. -/
theorem weakGlobalDim_op_eq_weakGlobalDim (R : Type u) [Ring R] :
    weakGlobalDim Rᵐᵒᵖ = weakGlobalDim R :=
  le_antisymm ((weakGlobalDim_le_weakGlobalDim_op (S := Rᵐᵒᵖ)).trans
    (weakGlobalDim_eq_of_ringEquiv (RingEquiv.opOp R).symm).le)
    weakGlobalDim_le_weakGlobalDim_op

/-- **The weak global dimension is at most the right global dimension** (Lam, *Lectures on Modules
and Rings*, (5.59)): `w.gl.dim R ≤ r.gl.dim R`. -/
theorem weakGlobalDim_le_globalDimension_op (R : Type u) [Ring R] :
    weakGlobalDim R ≤ globalDimension.{u} Rᵐᵒᵖ :=
  (weakGlobalDim_op_eq_weakGlobalDim R).symm.le.trans (weakGlobalDim_le_globalDimension Rᵐᵒᵖ)

end DartLean
