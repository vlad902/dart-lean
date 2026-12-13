module

public import DartLean.Slop.FPF.FPFUniformComponents -- shake: keep
public import DartLean.Slop.QuasiFrobenius.DualRing -- shake: keep

@[expose] public section

/-! # The dual of a simple right ideal in a left FPF ring -/

namespace DartLean.FPFRightSocle

open MulOpposite FPFSocle

universe u

variable {R : Type u} [Ring R]
variable (S : Ideal Rᵐᵒᵖ) [hsS : IsSimpleModule Rᵐᵒᵖ S]

abbrev H := S →ₗ[Rᵐᵒᵖ] R

def eval (s : S) : H S →ₗ[R] R where
  toFun f := f s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ι : Type*} (B : Module.Basis ι (Module.End Rᵐᵒᵖ S) S)

theorem exists_basis_selector (F : Finset ι) (i : ι) (t : S) [DecidableEq ι] :
    ∃ r : Rᵐᵒᵖ, ∀ j ∈ F, r • B j = if j = i then t else 0 := by
  classical
  let g : Module.End (Module.End Rᵐᵒᵖ S) S := B.constr ℕ fun j => if j = i then t else 0
  obtain ⟨r, hr⟩ := jacobson_density g (F.image B)
  exact ⟨r, fun j hj => (hr _ (Finset.mem_image_of_mem _ hj)).symm.trans (B.constr_basis _ _ _)⟩

private noncomputable abbrev evaluations (W : Submodule R (H S)) : Ideal R :=
  ⨆ j, W.map (eval S (B j))

private theorem sum_eval_injective (F : Finset ι) (v w : ι → H S)
    (h : ∑ j ∈ F, v j (B j) = ∑ j ∈ F, w j (B j)) :
    ∀ j ∈ F, v j = w j := by
  classical
  intro i hi
  ext t
  obtain ⟨r, hr⟩ := exists_basis_selector S B F i t
  have eq (z : ι → H S) : (∑ j ∈ F, z j (B j)) * r.unop = z i t := by
    rw [Finset.sum_mul]
    -- Only one coordinate survives under the selector.
    calc
      ∑ j ∈ F, z j (B j) * r.unop = ∑ j ∈ F, z j (r • B j) := by
        exact Finset.sum_congr rfl fun j _ => (map_smul (z j) r (B j)).symm
      _ = ∑ j ∈ F, if j = i then z j t else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hr j hj]
        split_ifs <;> simp
      _ = z i t := by simp [hi]
  rw [← eq v, ← eq w, h]

private theorem disjoint_evaluations {U V : Submodule R (H S)} (hd : Disjoint U V) :
    Disjoint (evaluations S B U) (evaluations S B V) := by
  classical
  rw [disjoint_iff_inf_le]
  intro z hz
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hz.1
  obtain ⟨G, hG⟩ := Submodule.mem_iSup_iff_exists_finset.mp hz.2
  have get (W : Submodule R (H S)) (E : Finset ι)
      (hm : z ∈ ⨆ j ∈ E, W.map (eval S (B j))) (hE : E ⊆ F ∪ G) :
      ∃ v : ι → H S, (∀ j, v j ∈ W) ∧ (∑ j ∈ F ∪ G, v j (B j)) = z := by
    have hle : (⨆ j ∈ E, W.map (eval S (B j))) ≤ ⨆ j ∈ F ∪ G, W.map (eval S (B j)) :=
      iSup₂_le fun j hj => le_iSup₂ (f := fun j (_ : j ∈ F ∪ G) => W.map (eval S (B j))) j (hE hj)
    have hh := hle hm
    obtain ⟨a, ha⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ z).mp hh
    choose v hv using fun j => (a j).property
    exact ⟨v, fun j => (hv j).1, (Finset.sum_congr rfl fun j _ => (hv j).2).trans ha⟩
  obtain ⟨v, hv, hvz⟩ := get U F hF Finset.subset_union_left
  obtain ⟨w, hw, hwz⟩ := get V G hG Finset.subset_union_right
  have he := sum_eval_injective S B (F ∪ G) v w (hvz.trans hwz.symm)
  rw [← hvz, Submodule.mem_bot]
  exact Finset.sum_eq_zero fun j hj => by
    have hzero : v j = 0 := hd.le_bot ⟨hv j, he j hj ▸ hw j⟩
    rw [hzero, LinearMap.zero_apply]

include hsS in
/-- The left module of homomorphisms from a simple right ideal to the ring is uniform. -/
theorem hom_uniform (hf : P_79.left R) :
    ∀ U V : Submodule R (H S), U ≠ ⊥ → V ≠ ⊥ → U ⊓ V ≠ ⊥ := by
  classical
  let : Nontrivial S := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  let : DivisionRing (Module.End Rᵐᵒᵖ S) := Module.End.instDivisionRing
  let B := Module.Free.chooseBasis (Module.End Rᵐᵒᵖ S) S
  intro U V hU hV hcon
  have hd := disjoint_evaluations S B (disjoint_iff.mpr hcon)
  have get (W : Submodule R (H S)) (hW : W ≠ ⊥) {b : R}
      (hb : ∀ x ∈ evaluations S B W, x * b = 0) : ∀ t : S, op b • t = 0 := by
    obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hfi := (f.injective_or_eq_zero).resolve_right hf0
    intro t
    induction B.span_eq.ge (show t ∈ (⊤ : Submodule (Module.End Rᵐᵒᵖ S) S) by trivial) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      apply hfi
      rw [map_smul, map_zero]
      exact hb _ (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hfW))
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, zero_add]
    | smul d x _ hx => rw [smul_comm, hx, smul_zero]
  obtain ⟨n, x, a, y, b, ha, hb, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hf (evaluations S B U) (evaluations S B V) (fun r hr hs =>
      hd.le_bot ⟨by simpa using hr 1, by simpa using hs 1⟩)
  obtain ⟨t, ht⟩ := exists_ne (0 : S)
  have eq (c d : R) (hcd : ∀ z : S, op d • z = 0) : op (c*d) • t = 0 := by
    rw [op_mul, mul_smul, hcd]
  have h0 : op (∑ i, (x i * a i + y i * b i)) • t = 0 := by
    rw [Finset.op_sum, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => by
      rw [op_add, add_smul, eq _ _ (get U hU (ha i)), eq _ _ (get V hV (hb i)), zero_add]
  rw [hsum, op_one, one_smul] at h0
  exact ht h0

end DartLean.FPFRightSocle
