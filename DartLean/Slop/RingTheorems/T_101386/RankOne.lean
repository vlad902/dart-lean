module

public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

namespace DartLean.DualACCP

/-! # Persistence of rank-one images on a semisimple module

When a family of endomorphisms with simple images realizes every hyperplane of an isotypic
semisimple module, the descending series of images has a nonzero stable term.
The stable term supplies successive preimages under the rank-one endomorphisms.
-/

open OrdinalApprox

universe u v

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Independence of simple submodules chosen from successive layers of a decreasing filtration. -/
private theorem independent_layers {ι : Type*} [LinearOrder ι]
    (L next : ι → Submodule R M) (hat : ∀ i, IsAtom (L i))
    (hdis : ∀ i, ¬L i ≤ next i) (hnext : ∀ i j, i < j → L j ≤ next i) :
    iSupIndep L := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm ?_ bot_le
  intro z hz
  by_contra hn
  have hne : z.support.Nonempty := Finset.ne_empty_iff_nonempty.mp
    (fun h => hn ((Submodule.mem_bot _).mpr (DFinsupp.support_eq_empty.mp h)))
  let i := z.support.min' hne
  have hi : i ∈ z.support := Finset.min'_mem _ _
  have hsum : ∑ j ∈ z.support, (z j : M) = 0 := by
    change DFinsupp.sumAddHom (fun i => (L i).subtype.toAddMonoidHom) z = 0 at hz
    simpa only [DFinsupp.sumAddHom_apply, DFinsupp.sum, LinearMap.toAddMonoidHom_coe,
      Submodule.subtype_apply] using hz
  have htail : ∑ j ∈ z.support.erase i, (z j : M) ∈ next i := by
    refine Submodule.sum_mem _ fun j hj => hnext i j ?_ (z j).property
    exact lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hj))
      (Ne.symm (Finset.ne_of_mem_erase hj))
  have hz0 : (z i : M) ∈ next i := by
    have h := Finset.sum_erase_add z.support (fun j => (z j : M)) hi
    rw [hsum, add_eq_zero_iff_eq_neg] at h
    rw [h] at htail
    simpa using (next i).neg_mem htail
  have hbot : L i ⊓ next i = ⊥ :=
    ((hat i).le_iff.mp inf_le_left).resolve_right (fun h => hdis i (h ▸ inf_le_right))
  have hz' : (z i : M) ∈ L i ⊓ next i := ⟨(z i).property, hz0⟩
  rw [hbot, Submodule.mem_bot] at hz'
  exact (DFinsupp.mem_support_iff.mp hi) (Subtype.ext hz')

/-- A homomorphism nonzero on each chosen layer, with values in a fixed simple module. -/
private theorem exists_nonzero_on_layers {ι : Type*} {T : Type*} [AddCommGroup T] [Module R T]
    [IsSemisimpleModule R M] [IsSimpleModule R T]
    (L : ι → Submodule R M) (hind : iSupIndep L) (hiso : ∀ i, Nonempty (L i ≃ₗ[R] T)) :
    ∃ f : M →ₗ[R] T, ∀ i, ∃ x ∈ L i, f x ≠ 0 := by
  classical
  let e := fun i => (hiso i).some
  let incl := DFinsupp.lsum ℕ (fun i => (L i).subtype)
  let sum := DFinsupp.lsum ℕ (fun i => (e i).toLinearMap)
  let equiv := LinearEquiv.ofInjective incl hind.dfinsupp_lsum_injective
  let onRange : incl.range →ₗ[R] T := sum.comp equiv.symm.toLinearMap
  obtain ⟨f, hf⟩ := LinearMap.surjective_comp_subtype_of_isComplemented
    (exists_isCompl incl.range) onRange
  refine ⟨f, fun i => ?_⟩
  let := IsSimpleModule.nontrivial R T
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  let z : Π₀ i, L i := DFinsupp.single i ((e i).symm t)
  have heq := LinearMap.congr_fun hf (incl.rangeRestrict z)
  refine ⟨((e i).symm t).val, ((e i).symm t).property, ?_⟩
  change f (incl z) = sum (equiv.symm (equiv z)) at heq
  rw [equiv.symm_apply_apply] at heq
  have hleft : incl z = ((e i).symm t).val := DFinsupp.lsum_single _ _ _ _
  have hright : sum z = t := (DFinsupp.lsum_single _ _ _ _).trans ((e i).apply_symm_apply t)
  rw [hleft, hright] at heq
  rw [heq]
  exact ht

variable {T : Type*} [AddCommGroup T] [Module R T]

/-- The span of selected images of a submodule under a family of endomorphisms. -/
private def images (G : Set (Module.End R M)) : Submodule R M →o Submodule R M where
  toFun K := ⨆ g : G, K.map g.val
  monotone' := fun _ _ h => iSup_mono fun _ => Submodule.map_mono h

/-- The descending approximation to the greatest fixed point never reaches zero. -/
theorem exists_nonzero_stable_images [IsSemisimpleModule R M] [IsSimpleModule R T]
    [Nontrivial M] (hiso : IsIsotypicOfType R M T) (G : Set (Module.End R M))
    (hker : ∀ f : M →ₗ[R] T, f ≠ 0 →
      ∃ g ∈ G, g.ker = f.ker ∧ IsAtom g.range) :
    ∃ K : Submodule R M, K ≠ ⊥ ∧ (⨆ g : G, K.map g.val) = K := by
  classical
  let F := images G
  have htop : F ⊤ ≤ ⊤ := le_top
  let A := gfpApprox F ⊤
  have hne : ∀ a, A a ≠ ⊥ := by
    intro a
    induction a using Ordinal.limitRecOn with
    | zero => rw [show A 0 = ⊤ from gfpApprox_zero F]; exact top_ne_bot
    | add_one a ih =>
      rw [show A (a + 1) = F (A a) from gfpApprox_add_one F htop a]
      obtain ⟨L, hat, hle⟩ := (eq_bot_or_exists_atom_le (A a)).resolve_left ih
      have : IsSimpleModule R L := isSimpleModule_iff_isAtom.mpr hat
      obtain ⟨e⟩ := hiso L
      obtain ⟨f, hf⟩ := LinearMap.surjective_comp_subtype_of_isComplemented
        (exists_isCompl L) e.toLinearMap
      let := IsSimpleModule.nontrivial R L
      obtain ⟨x, hx⟩ := exists_ne (0 : L)
      have hfx : f x ≠ 0 := fun h => hx (e.injective (by
        have := LinearMap.congr_fun hf x
        simpa [h] using this.symm))
      obtain ⟨g, hg, hker', -⟩ := hker f (fun h => hfx (by simp [h]))
      have hgx : g x ≠ 0 := by
        intro h
        apply hfx
        have hxg : (x : M) ∈ g.ker := h
        rwa [hker'] at hxg
      intro h
      apply hgx
      have hxF : g x ∈ F (A a) :=
        Submodule.mem_iSup_of_mem ⟨g, hg⟩ ⟨x, hle x.property, rfl⟩
      simpa [h] using hxF
    | limit a ha ih =>
      intro ha0
      have hstrict : ∀ b < a, F (A b) < A b := by
        intro b hb
        have hEq : A (b + 1) = F (A b) := gfpApprox_add_one F htop b
        have hle : A (b + 1) ≤ A b := gfpApprox_anti_right F (x := ⊤) (show b ≤ b + 1 by simp)
        rw [hEq] at hle
        refine lt_of_le_of_ne hle fun he => ih b hb ?_
        have hfix : A b ∈ Function.fixedPoints F := he
        exact (gfpApprox_eq_of_mem_fixedPoints F hb.le hfix).symm.trans ha0
      have hchoose : ∀ b : Set.Iio a, ∃ L : Submodule R M, IsAtom L ∧ L ≤ A b ∧
          ¬L ≤ F (A b) := by
        intro b
        have hAB : ¬ A b ≤ F (A b) := (hstrict b b.property).not_ge
        by_contra hn
        apply hAB
        refine (IsSemisimpleModule.sSup_simples_le (A b)).ge.trans (sSup_le ?_)
        intro L hL
        -- An atom outside the smaller term contradicts the assumption.
        exact Classical.byContradiction fun hle => hn ⟨L, isSimpleModule_iff_isAtom.mp hL.1, hL.2, hle⟩
      choose L hat hL hL' using hchoose
      have hnext : ∀ i j : Set.Iio a, i < j → L j ≤ F (A i) :=
        fun i j hij => (hL j).trans (gfpApprox_le_apply_gfpApprox_of_lt F hij)
      obtain ⟨f, hf⟩ := exists_nonzero_on_layers L
        (independent_layers L (fun i => F (A i)) hat hL' hnext)
        (fun i => @hiso (L i) (isSimpleModule_iff_isAtom.mpr (hat i)))
      have hn : f ≠ 0 := by
        have ha_pos : (0 : Ordinal) < a := bot_lt_iff_ne_bot.mpr (fun h =>
          ha.not_isMin (by rw [h]; exact isMin_bot))
        obtain ⟨x, -, hx⟩ := hf ⟨0, ha_pos⟩
        exact fun h => hx (by simp [h])
      obtain ⟨g, hg, hkg, hgr⟩ := hker f hn
      have hgrLe : ∀ i : Set.Iio a, g.range ≤ F (A i) := by
        intro i
        obtain ⟨x, hx, hfx⟩ := hf i
        have hgx : g x ≠ 0 := fun h => hfx (show x ∈ f.ker by rw [← hkg]; exact h)
        have hle : (A i).map g ≤ g.range := fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩
        have hmap : (A i).map g = g.range :=
          (hgr.le_iff.mp hle).resolve_left fun h =>
            hgx (show g x ∈ (⊥ : Submodule R M) by
              rw [← h]; exact ⟨x, hL i hx, rfl⟩)
        rw [← hmap]
        exact le_iSup (fun t : G => (A i).map t.val) ⟨g, hg⟩
      have hgrA : g.range ≤ A a := by
        rw [show A a = ⨅ b : Set.Iio a, A b from gfpApprox_of_isSuccLimit F ha]
        exact le_iInf fun i => (hgrLe i).trans (hstrict i i.property).le
      exact hgr.ne_bot (le_bot_iff.mp (ha0 ▸ hgrA))
  obtain ⟨a, ha⟩ := gfp_mem_range_gfpApprox F
  refine ⟨A a, hne a, ?_⟩
  change F (A a) = A a
  change A a = F.gfp at ha
  rw [ha, F.map_gfp]

end DartLean.DualACCP
