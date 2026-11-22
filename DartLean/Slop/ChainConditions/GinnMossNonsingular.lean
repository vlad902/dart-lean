module

public import DartLean.Slop.ChainConditions.GinnMoss

@[expose] public section

/-! # Ginn–Moss for nonsingular rings: socle meeting every ideal

A. W. Chatters and C. R. Hajarnavis, *Rings with Chain Conditions*, Pitman Research Notes 44
(1980), Theorem 4.17 (Ginn–Moss): a left and right Noetherian, right nonsingular ring whose right
socle meets every nonzero ideal is Artinian.  Here in this repo's left-handed reading
(`isArtinianRing_of_socle_meets`): left nonsingular, left socle meeting every nonzero two-sided
ideal.

The proof avoids Chatters–Hajarnavis's Artinian-radical theory (4.9–4.16) and Goldie's theorem
on `R / N`:

* `A` = the largest left ideal of finite length (it exists since `B` is left Noetherian; it is a
  two-sided ideal and contains the socle);
* `A = ∑ aᵢ B` is finitely generated on the right, so `x ↦ (x aᵢ)ᵢ` embeds `B ⧸ l(A)` into `Aⁿ`;
* a complement `C` of `U = l(A)` (so `U ⊕ C` is essential) embeds in `Aⁿ`, hence `C ≤ A`;
* any `x` in the two-sided ideal `r(A)` that also lies in the socle (`⊆ A`) is killed by `U` and
  by `C`, so its left annihilator is essential and `x = 0` by nonsingularity; as the socle meets
  every nonzero ideal, `r(A) = 0`;
* Lenagan's lemma (`GinnMoss.isArtinian_quotient_colon`) for the bimodule `_B A_B` makes
  `B ⧸ r(A) = B` right Artinian, and Hopkins–Levitzki gives left Artinian.
-/

universe u

namespace DartLean

namespace GinnMossNonsingular

open GinnMoss

variable {B : Type u} [Ring B]

/-- In a left Noetherian ring there is a largest left ideal of finite length. -/
theorem exists_largest_isArtinian [IsNoetherianRing B] :
    ∃ A : Ideal B, IsArtinian B A ∧ ∀ I : Ideal B, IsArtinian B I → I ≤ A := by
  obtain ⟨A, hA, hmax⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance :
    IsNoetherian B B) {I : Ideal B | IsArtinian B I} ⟨⊥, isArtinian_of_finite⟩
  refine ⟨A, hA, fun I hI => ?_⟩
  have : IsArtinian B A := hA
  have : IsArtinian B I := hI
  have hsup : IsArtinian B ↥(A ⊔ I) := inferInstance
  by_contra h
  exact hmax _ hsup (lt_of_le_of_ne le_sup_left fun he => h (he ▸ le_sup_right))

/-- The largest finite-length left ideal is closed under right multiplication. -/
theorem mul_mem_of_largest {A : Ideal B} (hA : IsArtinian B A)
    (hmax : ∀ I : Ideal B, IsArtinian B I → I ≤ A) {a : B} (ha : a ∈ A) (r : B) : a * r ∈ A := by
  let f : A →ₗ[B] B := (LinearMap.mulRight B r).comp A.subtype
  have : IsArtinian B (LinearMap.range f) := isArtinian_range f
  exact hmax _ this ⟨⟨a, ha⟩, rfl⟩

/-- **Ginn–Moss for nonsingular rings** (Chatters–Hajarnavis, *Rings with Chain Conditions*,
Thm 4.17; left-handed reading): a left and right Noetherian, left nonsingular ring whose left
socle meets every nonzero two-sided ideal is left and right Artinian. -/
theorem isArtinianRing_of_socle_meets [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ]
    (hns : IsLeftNonsingular B)
    (hmeet : ∀ J : TwoSidedIdeal B, J ≠ ⊥ → ∃ x ∈ J, x ≠ 0 ∧ x ∈ Ring.socle B) :
    IsArtinianRing B ∧ IsArtinianRing Bᵐᵒᵖ := by
  classical
  obtain ⟨A, hA, hmax⟩ := exists_largest_isArtinian (B := B)
  have hAmul : ∀ a ∈ A, ∀ r : B, a * r ∈ A := fun a ha r => mul_mem_of_largest hA hmax ha r
  have hsocA : Ring.socle B ≤ A := hmax _ inferInstance
  let T : TwoSidedIdeal B := TwoSidedIdeal.mk' (A : Set B) A.zero_mem A.add_mem A.neg_mem
    (fun {x y} hy => A.mul_mem_left x hy) (fun {x y} hx => hAmul x hx y)
  have hmemT : ∀ x, x ∈ T ↔ x ∈ A := fun x => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have : SMulCommClass Bᵐᵒᵖ B T := SMulCommClass.symm B Bᵐᵒᵖ T
  -- finiteness of `T` on both sides
  let f : T →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op x.val
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        change MulOpposite.op ((x : B) * r.unop) = r * MulOpposite.op (x : B)
        rw [MulOpposite.op_mul, MulOpposite.op_unop] }
  have : IsNoetherian Bᵐᵒᵖ T := isNoetherian_of_injective f fun x y h =>
    Subtype.ext (MulOpposite.op_injective h)
  have : IsNoetherian B T := isNoetherian_of_injective T.subtype Subtype.val_injective
  let g : T →ₗ[B] A :=
    { toFun := fun x => ⟨x.val, (hmemT _).mp x.property⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  have : IsArtinian B T := isArtinian_of_injective g fun x y h =>
    Subtype.ext (congrArg Subtype.val h :)
  -- finitely many right generators of `T`
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (⊤ : Submodule Bᵐᵒᵖ T))
  let φ : B →ₗ[B] (s → T) :=
    { toFun := fun x i => x • (i : T)
      map_add' := fun x y => by ext i; simp [add_smul]
      map_smul' := fun r x => by ext i; simp [mul_smul] }
  have hφ : ∀ x, φ x = 0 → ∀ a ∈ A, x * a = 0 := by
    intro x hx a ha
    have hspan : (⟨a, (hmemT a).mpr ha⟩ : T) ∈ Submodule.span Bᵐᵒᵖ (s : Set T) := by
      rw [hs]; exact Submodule.mem_top
    have key : ∀ t ∈ Submodule.span Bᵐᵒᵖ (s : Set T), x * (t : B) = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        have := congrFun hx ⟨t, ht⟩
        exact congrArg Subtype.val this
      | zero => simp
      | add t t' _ _ h h' => simp [mul_add, h, h']
      | smul r t _ h =>
        change x * ((t : B) * r.unop) = 0
        rw [← mul_assoc, h, zero_mul]
    exact key _ hspan
  -- a complement of `U = l(A)`
  let U : Ideal B := leftAnnihilator (A : Set B)
  obtain ⟨C, hUC, hess⟩ := exists_disjoint_sup_essential U
  have hCA : C ≤ A := by
    refine hmax C (isArtinian_of_injective (φ.comp C.subtype) fun c c' h => ?_)
    have h0 : φ ((c : B) - c') = 0 := by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
      rw [map_sub, h, sub_self]
    have hU : (c : B) - c' ∈ U := fun a ha => hφ _ h0 a ha
    have hC : (c : B) - c' ∈ C := C.sub_mem c.property c'.property
    have := (Submodule.disjoint_def.mp hUC) _ hU hC
    exact Subtype.ext (sub_eq_zero.mp this)
  -- `r(A) = 0`
  have hrA : ∀ y : B, (∀ a ∈ A, a * y = 0) → y = 0 := by
    let J : TwoSidedIdeal B := TwoSidedIdeal.mk' {y | ∀ a ∈ A, a * y = 0}
      (fun a _ => mul_zero a)
      (fun {x y} hx hy a ha => by rw [mul_add, hx a ha, hy a ha, add_zero])
      (fun {x} hx a ha => by rw [mul_neg, hx a ha, neg_zero])
      (fun {x y} hy a ha => by rw [← mul_assoc, hy _ (hAmul a ha x)])
      (fun {x y} hx a ha => by rw [← mul_assoc, hx a ha, zero_mul])
    have hmemJ : ∀ y, y ∈ J ↔ ∀ a ∈ A, a * y = 0 := fun y => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
    by_contra hne
    push Not at hne
    obtain ⟨y, hyA, hy0⟩ := hne
    have hJ : J ≠ ⊥ := fun h => hy0 (by
      have : y ∈ J := (hmemJ y).mpr hyA
      rw [h] at this
      exact (TwoSidedIdeal.mem_bot _).mp this)
    obtain ⟨x, hxJ, hx0, hxs⟩ := hmeet J hJ
    rw [hmemJ] at hxJ
    refine hx0 (hns x (hess.mono (sup_le (fun u hu => ?_) (fun c hc => ?_))))
    · exact mem_leftAnnihilator_singleton.mpr (hu x (hsocA hxs))
    · exact mem_leftAnnihilator_singleton.mpr (hxJ c (hCA hc))
  -- Lenagan for `N = ⊥ ≤ N' = ⊤`
  have hbot : IsBi Bᵐᵒᵖ (⊥ : Submodule B T) := fun r m hm => by
    rw [Submodule.mem_bot] at hm ⊢
    rw [hm, smul_zero]
  have htop : IsBi Bᵐᵒᵖ (⊤ : Submodule B T) := fun _ _ _ => Submodule.mem_top
  have hArt := isArtinian_quotient_colon (R := Bᵐᵒᵖ) ⊤ ⊥ hbot htop bot_le
  have hcol : colon ⊥ ⊤ hbot = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    refine MulOpposite.unop_injective (hrA _ fun a ha => ?_)
    have := hy ⟨a, (hmemT a).mpr ha⟩ Submodule.mem_top
    rw [Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  have hop : IsArtinianRing Bᵐᵒᵖ :=
    isArtinianRing_of_isNilpotent _ ⟨1, by rw [Submodule.pow_one, hcol]; rfl⟩ hArt
  have : IsSemiprimaryRing B := (TauCeti.isSemiprimaryRing_mulOpposite_iff B).mp inferInstance
  exact ⟨IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance, hop⟩

/-- **Subdirectly irreducible version** (the DaRT encoding of C-H 4.17): a left and right
Noetherian, left nonsingular, subdirectly irreducible ring with nonzero left socle is left and
right Artinian.  The monolith lies in the (nonzero, two-sided) socle and in every nonzero ideal. -/
theorem isArtinianRing_of_subdirectlyIrreducible [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ]
    (hns : IsLeftNonsingular B)
    (hsi : ∃ I : TwoSidedIdeal B, I ≠ ⊥ ∧ ∀ J : TwoSidedIdeal B, J ≠ ⊥ → I ≤ J)
    (hsoc : Ring.socle B ≠ ⊥) : IsArtinianRing B ∧ IsArtinianRing Bᵐᵒᵖ := by
  obtain ⟨H, hH, hHmin⟩ := hsi
  refine isArtinianRing_of_socle_meets hns fun J hJ => ?_
  have hS : (Ring.socle B).toTwoSided ≠ ⊥ := fun h => hsoc (by
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ (Ring.socle B).toTwoSided := Ideal.mem_toTwoSided.mpr hx
    rw [h] at this
    exact (Submodule.mem_bot _).mpr ((TwoSidedIdeal.mem_bot _).mp this))
  obtain ⟨x, hxH, hx0⟩ : ∃ x ∈ H, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hH (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (hc x hx))
  exact ⟨x, hHmin J hJ hxH, hx0, Ideal.mem_toTwoSided.mp (hHmin _ hS hxH)⟩

end GinnMossNonsingular

end DartLean
