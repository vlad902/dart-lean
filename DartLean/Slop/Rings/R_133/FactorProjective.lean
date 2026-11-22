module

public import DartLean.Slop.Rings.R_133.Coproduct
public import DartLean.Slop.Rings.R_133.IdempotentSimpleModule
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import DartLean.Slop.Rings.R_133.BergmanUnitizedFactor
public import DartLean.Slop.FreeAlgebra.CoproductHereditary
public import DartLean.Slop.Rings.R_133.CoproductWordsCode

@[expose] public section

/-! # `M₂(R_133)` is left hereditary

The coproduct structure of `R_133` (`Coproduct.lean`) with the well-ordered code
`CoprodWords.ordCode` is a `Bergman.StrO` on `T = M₂(R_133)`.  Its factor `M₂(k)` is semisimple;
its factor `A_X` (unitized finitary matrices) is not, but it satisfies the hypotheses of
`Bergman.StrO.projective_of_unitized` with `i₁ = 0`:

* `hJ`: products of two `A_X`-letters lie in `J = span {e₁₁, a_x, b_x, c_xy}`;
* `hU` (local units): an element `t` of `ker prW` is killed by `f_F = e₀₀ - Σ_{x ∈ F} c_xx` for a
  large finite `F ⊆ X`, and `1 - f_F = e₁₁ + Σ_{x ∈ F} a_x b_x`;
* `hK`: `V = A_X e₁₁ = span {e₁₁, a_x}` is a simple projective `A_X`-module, every `z` with
  `e₁₁ z = z ≠ 0` generates a copy of `V`, and so every `A_X`-submodule of `ker prW` is a sum of
  copies of `V` — semisimple and projective.

Hence `projective_ideal_of_factors` applies: every left ideal of `M₂(R_133)` is projective.
-/

namespace DartLean

namespace R_133

open CoprodWords Matrix R_133

universe u

variable (prm : R_133.Param.{u})

/-- The letters, well-ordered into the ordinals. -/
noncomputable def ordF : Let prm → Ordinal.{u} := fun x => Ordinal.typein WellOrderingRel x

theorem ordF_injective : Function.Injective (ordF prm) := Ordinal.typein_injective _

open scoped Classical in
/-- **The coproduct structure on `M₂(R_133)`.** -/
noncomputable def St : Bergman.StrO (alph prm) prm.K (TT prm) (ℕ ×ₗ Colex (ℕ →₀ Ordinal.{u})) :=
  NF.toStrO (H prm) (β prm) (E prm) (hE prm) (γ prm) (hγ prm) (hgen prm)
    (ordCode (alph prm) (ordF prm)) (ordCode_injective _ _ (ordF_injective prm))
    (ordCode_len _ _) (ordCode_cons _ _)

theorem St_E (i : Fin 2) : (St prm).E i = single i i 1 := rfl

theorem St_lv (x : Let prm) : (St prm).lv x = lval prm x := by
  change ((B prm _ _ : A prm _) : TT prm) = _
  rw [B_coe]; rfl

/-- The factor `A_X` inside `T`. -/
noncomputable def 𝒜 : Subalgebra prm.K (TT prm) := (St prm).alg (some false)

theorem mem_𝒜 {a : TT prm} : a ∈ 𝒜 prm ↔ a ∈ (St prm).AO (some false) := Iff.rfl

theorem lval_mem_AO (z : prm.X ⊕ prm.X ⊕ (prm.X × prm.X)) :
    lval prm (.inl z) ∈ (St prm).AO (some false) := by
  rw [← St_lv]; exact Submodule.subset_span (Or.inr ⟨.inl z, rfl, rfl⟩)

theorem E_mem_AO (i : Fin 2) : (single i i 1 : TT prm) ∈ (St prm).AO (some false) :=
  Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem lval_mem_J (z : prm.X ⊕ prm.X ⊕ (prm.X × prm.X)) :
    lval prm (.inl z) ∈ (St prm).Jsp false 0 := by
  rw [← St_lv]; exact Submodule.subset_span (Or.inr ⟨.inl z, rfl, rfl⟩)

theorem E1_mem_J : (single 1 1 1 : TT prm) ∈ (St prm).Jsp false 0 :=
  Submodule.subset_span (Or.inl ⟨1, by decide, rfl⟩)

/-! ### `hJ` -/

theorem hJ (x y : Let prm) (hx : (alph prm).fac x = false) (hy : (alph prm).fac y = false) :
    (St prm).lv x * (St prm).lv y ∈ (St prm).Jsp false 0 := by
  obtain ⟨x, rfl⟩ := fac_eq_false prm hx
  obtain ⟨y, rfl⟩ := fac_eq_false prm hy
  rw [St_lv, St_lv]
  exact lval_mul_lval_mem prm _ (lval_mem_J prm) (E1_mem_J prm) x y

/-! ### Local units (`hU`) -/

/-- `1 - Σ_{x ∈ F} x x*`. -/
noncomputable def eF (F : Finset prm.X) : R_133 prm := 1 - ∑ x ∈ F, gE prm x * gS prm x

theorem eF_mul_gE {F : Finset prm.X} {z : prm.X} (hz : z ∈ F) : eF prm F * gE prm z = 0 := by
  classical
  rw [eF, sub_mul, one_mul, Finset.sum_mul]
  rw [Finset.sum_eq_single z (fun x _ hxz => by rw [mul_assoc, gS_mul_gE_of_ne prm hxz, mul_zero])
    (fun h => absurd hz h), mul_assoc, gS_mul_gE_self, mul_one, sub_self]

theorem eF_idem (F : Finset prm.X) : eF prm F * eF prm F = eF prm F := by
  classical
  have hs : (∑ x ∈ F, gE prm x * gS prm x) * (∑ y ∈ F, gE prm y * gS prm y) =
      ∑ x ∈ F, gE prm x * gS prm x := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, gS_mul_gE_mul, mul_ite, mul_zero, Finset.sum_ite_eq]
    simp_all
  rw [eF, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hs]; abel

/-- `f_F = e₀₀ - Σ_{x ∈ F} c_xx`. -/
noncomputable def fF (F : Finset prm.X) : TT prm := single 0 0 (eF prm F)

theorem fF_eq (F : Finset prm.X) :
    fF prm F = single 0 0 1 - ∑ x ∈ F, lval prm (.inl (.inr (.inr (x, x)))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fF, eF, lval, lsrc, ltgt, lent, Matrix.sum_apply]

theorem fF_mem_AO (F : Finset prm.X) : fF prm F ∈ (St prm).AO (some false) := by
  rw [fF_eq]
  exact sub_mem (E_mem_AO prm 0) (sum_mem fun x _ => lval_mem_AO prm _)

theorem fF_sub_mem_J (F : Finset prm.X) : fF prm F - (St prm).E 0 ∈ (St prm).Jsp false 0 := by
  rw [fF_eq, St_E, sub_sub_cancel_left]
  exact neg_mem (sum_mem fun x _ => lval_mem_J prm _)

theorem fF_mul_E0 (F : Finset prm.X) : fF prm F * (St prm).E 0 = fF prm F := by
  rw [fF, St_E, single_mul_single']; simp

theorem fF_idem (F : Finset prm.X) : fF prm F * fF prm F = fF prm F := by
  rw [fF, single_mul_single']; simp [eF_idem]

theorem one_sub_fF (F : Finset prm.X) :
    1 - fF prm F = single 1 1 1 +
      ∑ x ∈ F, lval prm (.inl (.inl x)) * lval prm (.inl (.inr (.inl x))) := by
  have h1 : (1 : TT prm) = single 0 0 1 + single 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [fF_eq, h1]
  have : ∀ x, lval prm (.inl (.inl x)) * lval prm (.inl (.inr (.inl x))) =
      lval prm (.inl (.inr (.inr (x, x)))) := fun x => by
    simp only [lval, lsrc, ltgt, lent, single_mul_single']; simp
  simp only [this]; abel

open scoped Classical in
/-- The letter of `X` that an `A_X`-letter starts with (none for `b_x`). -/
noncomputable def headZ : Let prm → Finset prm.X
  | .inl (.inl z) => {z}
  | .inl (.inr (.inr (z, _))) => {z}
  | _ => ∅

/-- The letter of `X` that a monomial's `A_X`-head starts with. -/
noncomputable def headX (u : (alph prm).Mono) : Finset prm.X :=
  match u.val.1 with
  | y :: _ => headZ prm y
  | [] => ∅

theorem fF_mul_lval {F : Finset prm.X} (z : prm.X ⊕ prm.X ⊕ (prm.X × prm.X))
    (hz : headZ prm (.inl z) ⊆ F) : fF prm F * lval prm (.inl z) = 0 := by
  rcases z with z | z | ⟨z, w⟩
  · have : z ∈ F := hz (by simp [headZ])
    simp [fF, lval, lsrc, ltgt, lent, eF_mul_gE prm this]
  · simp [fF, lval, lsrc, ltgt]
  · have : z ∈ F := hz (by simp [headZ])
    simp [fF, lval, lsrc, ltgt, lent, ← mul_assoc, eF_mul_gE prm this]

theorem fF_mul_bas {F : Finset prm.X} {u : (alph prm).Mono}
    (hu : u ∉ Bergman.StrO.W1 false (0 : Fin 2)) (hF : headX prm u ⊆ F) :
    fF prm F * (St prm).bas u = 0 := by
  by_cases hd : u.hd = some false
  · obtain ⟨⟨w, i⟩, hv⟩ := u
    cases w with
    | nil => simp [Alph.Mono.hd] at hd
    | cons y w =>
        have hy : (alph prm).fac y = false := by simpa [Alph.Mono.hd] using hd
        obtain ⟨z, rfl⟩ := fac_eq_false prm hy
        rw [(St prm).bas_of_cons hv, ← mul_assoc, St_lv, fF_mul_lval prm z hF, zero_mul]
  · have hst : u.st ≠ 0 := fun h => hu ⟨hd, h⟩
    have hst1 : u.st = 1 := by
      have := u.st.isLt; omega
    rw [← (St prm).E_st_mul_bas u, hst1, ← mul_assoc, St_E, fF, single_mul_single']
    simp

theorem exists_fF {t : TT prm} (ht : (St prm).prW false 0 t = 0) :
    ∃ F, fF prm F * t = 0 := by
  classical
  set F := ((St prm).supp t).biUnion (headX prm) with hFdef
  refine ⟨F, ?_⟩
  have hW := ((St prm).prW_eq_zero_iff false 0 t).1 ht
  have hsum := (St prm).repr_sum_supp t
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [mul_smul_comm, fF_mul_bas prm (hW u hu) (Finset.subset_biUnion_of_mem _ hu), smul_zero]

theorem hU (t : TT prm) (ht : (St prm).prW false 0 t = 0) :
    ∃ f ∈ (St prm).AO (some false), f * f = f ∧ f - (St prm).E 0 ∈ (St prm).Jsp false 0 ∧
      f * (St prm).E 0 = f ∧ f * t = 0 := by
  obtain ⟨F, hF⟩ := exists_fF prm ht
  exact ⟨fF prm F, fF_mem_AO prm F, fF_idem prm F, fF_sub_mem_J prm F, fF_mul_E0 prm F, hF⟩

/-- Every `t ∈ ker prW` is `e₁₁ t + Σ_{x ∈ F} a_x (b_x t)`. -/
theorem decomp {t : TT prm} (ht : (St prm).prW false 0 t = 0) :
    ∃ F : Finset prm.X, t = single 1 1 1 * t +
      ∑ x ∈ F, lval prm (.inl (.inl x)) * (lval prm (.inl (.inr (.inl x))) * t) := by
  obtain ⟨F, hF⟩ := exists_fF prm ht
  refine ⟨F, ?_⟩
  have : (1 - fF prm F) * t = t := by rw [sub_mul, hF, one_mul, sub_zero]
  calc t = (1 - fF prm F) * t := this.symm
    _ = _ := by rw [one_sub_fF, add_mul, Finset.sum_mul]; simp only [mul_assoc]

/-! ### The simple projective module `V = A_X e₁₁` (`hK`) -/

/-- `e₁₁ ∈ A_X`. -/
noncomputable def e₁ : 𝒜 prm := ⟨single 1 1 1, (mem_𝒜 prm).2 (E_mem_AO prm 1)⟩
/-- `a_x ∈ A_X`. -/
noncomputable def aA (x : prm.X) : 𝒜 prm := ⟨lval prm (.inl (.inl x)), (mem_𝒜 prm).2 (lval_mem_AO prm _)⟩
/-- `b_x ∈ A_X`. -/
noncomputable def bA (x : prm.X) : 𝒜 prm := ⟨lval prm (.inl (.inr (.inl x))), (mem_𝒜 prm).2 (lval_mem_AO prm _)⟩

theorem e₁_mul_bA (x : prm.X) : e₁ prm * bA prm x = bA prm x := by
  apply Subtype.ext
  change single 1 1 1 * lval prm _ = lval prm _
  simp [lval, lsrc, ltgt]

theorem e₁_idem : e₁ prm * e₁ prm = e₁ prm := by
  apply Subtype.ext
  change (single 1 1 1 : TT prm) * single 1 1 1 = single 1 1 1
  simp

/-- Entries of elements of `A_X`. -/
theorem entries_of_mem {a : TT prm} (ha : a ∈ (St prm).AO (some false)) :
    a 1 1 ∈ Set.range (algebraMap prm.K (R_133 prm)) ∧
      a 0 1 ∈ Submodule.span prm.K (Set.range (gE prm)) := by
  induction ha using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨i, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [St_E]
        fin_cases i
        · exact ⟨⟨0, by simp⟩, by simp⟩
        · exact ⟨⟨1, by simp⟩, by simp⟩
      · obtain ⟨z, rfl⟩ := fac_eq_false prm hx
        rw [St_lv]
        rcases z with z | z | ⟨z, w⟩
        · exact ⟨⟨0, by simp [lval, lsrc, ltgt]⟩,
            by simpa [lval, lsrc, ltgt, lent] using
              Submodule.subset_span (R := prm.K) (s := Set.range (gE prm)) ⟨z, rfl⟩⟩
        · exact ⟨⟨0, by simp [lval, lsrc, ltgt]⟩, by simp [lval, lsrc, ltgt]⟩
        · exact ⟨⟨0, by simp [lval, lsrc, ltgt]⟩, by simp [lval, lsrc, ltgt]⟩
  | zero => exact ⟨⟨0, by simp⟩, by simp⟩
  | add a b _ _ ha hb =>
      obtain ⟨⟨c, hc⟩, ha'⟩ := ha
      obtain ⟨⟨d, hd⟩, hb'⟩ := hb
      exact ⟨⟨c + d, by simp [hc, hd]⟩, by simpa using add_mem ha' hb'⟩
  | smul c a _ ha =>
      obtain ⟨⟨d, hd⟩, ha'⟩ := ha
      refine ⟨⟨c * d, by simp [hd, Algebra.smul_def]⟩, by simpa using Submodule.smul_mem _ c ha'⟩

/-- **`V` is simple**: every nonzero `v = v e₁₁` generates `e₁₁`. -/
theorem exists_mul_eq_e₁ {v : 𝒜 prm} (hv1 : v * e₁ prm = v) (hv0 : v ≠ 0) :
    ∃ b : 𝒜 prm, b * v = e₁ prm := by
  classical
  obtain ⟨V, hVm⟩ := v
  have hV1 : V * single 1 1 1 = V := congrArg Subtype.val hv1
  have hcol : ∀ i, V i 0 = 0 := fun i => by
    have := congrFun (congrFun hV1 i) 0
    rw [← this]; simp [Matrix.mul_apply]
  obtain ⟨⟨l, hl⟩, h01⟩ := entries_of_mem prm ((mem_𝒜 prm).1 hVm)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h01
  have hVeq : V = single 0 1 (V 0 1) + single 1 1 (V 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcol]
  by_cases hc0 : c = 0
  · have h01' : V 0 1 = 0 := by rw [← hc, hc0]; simp
    have hl0 : l ≠ 0 := by
      rintro rfl
      apply hv0; apply Subtype.ext
      change V = 0
      rw [hVeq, h01', ← hl]; simp
    refine ⟨l⁻¹ • e₁ prm, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_smul]
    change l⁻¹ • (single 1 1 1 : TT prm) * V = single 1 1 1
    rw [hVeq, h01', ← hl]
    have key : (single 1 1 1 : TT prm) *
        (single 0 1 0 + single 1 1 (algebraMap prm.K (R_133 prm) l)) =
        single 1 1 (algebraMap prm.K (R_133 prm) l) := by
      simp
    rw [smul_mul_assoc, key, smul_single, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hl0,
      map_one]
  · obtain ⟨x, hx⟩ : ∃ x, c x ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (Finsupp.ext h)
    refine ⟨(c x)⁻¹ • bA prm x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_smul]
    change (c x)⁻¹ • lval prm (.inl (.inr (.inl x))) * V = single 1 1 1
    have hs : gS prm x * V 0 1 = algebraMap prm.K (R_133 prm) (c x) := by
      rw [← hc, Finsupp.sum, Finset.mul_sum]
      simp only [mul_smul_comm, gS_mul_gE, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hmem
      · rw [Algebra.algebraMap_eq_smul_one]
      · exact absurd (Finsupp.mem_support_iff.2 hx) hmem
    rw [hVeq]
    simp only [lval, lsrc, ltgt, lent, mul_add, smul_mul_assoc, single_mul_single']
    simp only [add_zero, smul_single, hs, ↓reduceIte,
      zero_ne_one, smul_zero]
    rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hx, map_one]

/-! ### `hK`: submodules of `ker prW` -/

theorem e₁_ne_zero : e₁ prm ≠ 0 := fun h => single_one_one_ne_zero prm (congrArg Subtype.val h)

theorem hK (P₀ : Submodule (𝒜 prm) (TT prm)) (hP : ∀ t ∈ P₀, (St prm).prW false 0 t = 0) :
    IsSemisimpleModule (𝒜 prm) P₀ ∧ Module.Projective (𝒜 prm) P₀ := by
  classical
  refine R_133.semisimple_projective (e₁_idem prm) (e₁_ne_zero prm)
    (fun v hv1 hv0 => exists_mul_eq_e₁ prm hv1 hv0) (fun t => ?_)
  obtain ⟨F, hF⟩ := decomp prm (hP t t.property)
  refine ⟨F.image fun x => (aA prm x, bA prm x), ?_, Subtype.ext ?_⟩
  · intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    exact e₁_mul_bA prm x
  · rw [Submodule.coe_add, Submodule.coe_sum, Finset.sum_image]
    · exact hF
    · intro x _ y _ hxy
      have := congrArg (fun q : 𝒜 prm × 𝒜 prm => ((q.1 : 𝒜 prm) : TT prm)) hxy
      simp only [aA, lval, lsrc, ltgt, lent] at this
      have h01 := congrFun (congrFun this 0) 1
      simp only [single_apply_same] at h01
      have := congrArg (gS prm x * ·) h01
      simp only [gS_mul_gE_self] at this
      by_contra hne
      rw [gS_mul_gE_of_ne prm hne] at this
      exact one_ne_zero this

/-! ### The `M₂(k)` factor is semisimple -/

theorem mT_isSys : MatrixUnits.IsSys (mT prm) := fun i j j' l => mT_mul prm i j j' l

theorem mT_sum : ∑ i, mT prm i i = 1 := by
  apply Subtype.ext
  rw [Fin.sum_univ_two, Subalgebra.coe_add, Subalgebra.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mT]

instance isSemisimpleRing_A_true : IsSemisimpleRing (A prm true) := by
  let f := MatrixUnits.algHom (k := prm.K) (mT_isSys prm) (mT_sum prm)
  refine RingHom.isSemisimpleRing_of_surjective f.toRingHom fun a => ?_
  have : a ∈ f.range := by
    obtain ⟨a, ha⟩ := a
    change a ∈ Submodule.span prm.K (Set.range (bv prm true)) at ha
    induction ha using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨τ, rfl⟩ := hg
        refine ⟨single (NF.lIdx τ) (NF.rIdx τ) 1, ?_⟩
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MatrixUnits.algHom_single]
        apply Subtype.ext
        change single _ _ 1 = single _ _ _
        rw [bent_true]
    | zero => exact zero_mem _
    | add a b ha hb iha ihb => exact add_mem iha ihb
    | smul c a ha iha => exact Subalgebra.smul_mem _ iha c
  exact this

/-! ### `M₂(R_133)` is left hereditary -/

open scoped Classical in
/-- **Every left ideal of `M₂(R_133)` is projective.** -/
theorem projective_ideal (L : Submodule (TT prm) (TT prm)) : Module.Projective (TT prm) L :=
  NF.projective_ideal_of_factors (H prm) (β prm) (E prm) (hE prm) (γ prm) (hγ prm) (hgen prm)
    (ordCode (alph prm) (ordF prm)) (ordCode_injective _ _ (ordF_injective prm))
    (ordCode_len _ _) (ordCode_cons _ _)
    (fun l => by
      cases l
      · exact Or.inr fun P => Bergman.StrO.projective_of_unitized (St prm) false 0 (hJ prm)
          (hU prm) (hK prm) P
      · exact Or.inl (isSemisimpleRing_A_true prm)) L

end R_133

end DartLean
