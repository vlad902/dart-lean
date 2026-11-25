module

public import DartLean.Slop.Rings.R_133.CleanFrame
public import DartLean.Slop.Rings.R_133.CleanFock
import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! # The scalar word compression as a marked matrix corner -/

namespace DartLean.R_133

open CohnPath

namespace MomentWordData

variable {prm : R_133.Param} {a : R_133 prm} (d : MomentWordData prm a)

abbrev Index := Σ j : d.Tags, {i // i ∈ d.words j}

abbrev V := ∀ j : d.Tags, {i // i ∈ d.words j} →₀ prm.K

noncomputable instance : Finite d.Index := by
  let := d.tagFinite
  infer_instance

/-- Flatten the tag fibers into a single basis. -/
noncomputable def coordinateEquiv : d.V ≃ₗ[prm.K] (d.Index → prm.K) where
  toFun v i := v i.1 i.2
  invFun v j := (Finsupp.linearEquivFunOnFinite prm.K prm.K _).symm (fun i => v ⟨j, i⟩)
  left_inv v := by
    funext j
    apply (Finsupp.linearEquivFunOnFinite prm.K prm.K _).injective
    funext i
    change (Finsupp.linearEquivFunOnFinite prm.K prm.K _)
      ((Finsupp.linearEquivFunOnFinite prm.K prm.K _).symm (fun i => v j i)) i = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  right_inv v := by
    funext i
    obtain ⟨j, i⟩ := i
    exact congrFun ((Finsupp.linearEquivFunOnFinite prm.K prm.K _).apply_symm_apply
      (fun i => v ⟨j, i⟩)) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def basis : Module.Basis d.Index prm.K d.V :=
  (Pi.basisFun prm.K d.Index).map d.coordinateEquiv.symm

theorem basis_repr (v : d.V) (i : d.Index) : d.basis.repr v i = v i.1 i.2 := by
  simp [basis]
  rfl

open scoped Classical in
theorem basis_apply (i : d.Index) (j : d.Tags) (k : {m // m ∈ d.words j}) :
    d.basis i j k = if (⟨j, k⟩ : d.Index) = i then 1 else 0 := by
  have h := d.basis_repr (d.basis i) ⟨j, k⟩
  rw [Module.Basis.repr_self, Finsupp.single_apply] at h
  simpa [eq_comm] using h.symm

open scoped Classical in
theorem tagged_entry (A : End_ prm) (i j : d.Index) :
    d.basis.repr (taggedCompression d.words A (d.basis j)) i =
      if i.1 = j.1 then entry prm A j.2.val i.2.val else 0 := by
  classical
  rw [d.basis_repr]
  change compressWords (d.words i.1) A (d.basis j i.1) i.2 = _
  obtain ⟨it, iw⟩ := i
  obtain ⟨jt, jw⟩ := j
  by_cases h : it = jt
  · subst jt
    rw [ite_eq_left rfl]
    have heq : d.basis ⟨it, jw⟩ it = Finsupp.single jw 1 := by
      ext k
      rw [d.basis_apply, Finsupp.single_apply]
      simp [eq_comm]
    rw [heq]
    change A ((Finsupp.single jw 1).mapDomain Subtype.val) iw.val = _
    rw [Finsupp.mapDomain_single]
    rfl
  · rw [ite_eq_right h]
    have hz : d.basis ⟨jt, jw⟩ it = 0 := by
      ext k
      rw [d.basis_apply, Finsupp.zero_apply, ite_eq_right]
      exact fun he => h (congrArg Sigma.fst he)
    rw [hz, map_zero, Finsupp.zero_apply]


open scoped Classical in
/-- The same marked frame realizes the compression both for (a) and for its square. -/
theorem exists_marked_frame [Fintype d.Index] [DecidableEq d.Index] :
    ∃ F : SplitFrame (R := R_133 prm) (ι := d.Index),
      F.idempotent * a * F.idempotent =
        (F.scalarEnd d.basis (taggedCompression d.words (rep prm a))).val ∧
      F.idempotent * (a ^ 2) * F.idempotent =
        (F.scalarEnd d.basis (taggedCompression d.words (rep prm a ^ 2))).val := by
  classical
  let := d.tagFinite
  obtain ⟨S₁, hS₁⟩ := rep_commute_app prm a
  obtain ⟨S₂, hS₂⟩ := rep_commute_app prm (a ^ 2)
  let word (i : d.Index) := i.2.val.2
  let supp (b : R_133 prm) (i : d.Index) :=
    (rep prm b (Finsupp.single ((), word i) 1)).support
  let bad := S₁ ∪ S₂ ∪ (Finset.univ : Finset d.Index).biUnion fun i =>
    (word i).toFinset ∪ (supp a i).biUnion (fun w => w.2.toFinset) ∪
      (supp (a ^ 2) i).biUnion (fun w => w.2.toFinset)
  let E := ((Fintype.equivFin d.Tags).toEmbedding.trans Fin.valEmbedding).trans
    ((bad.finite_toSet.infinite_compl).natEmbedding _)
  let m (j : d.Tags) : prm.X := (E j).val
  have hm : Function.Injective m := fun _ _ h => E.injective (Subtype.ext h)
  have hbad (j : d.Tags) : m j ∉ bad := (E j).property
  have hWord (i : d.Index) (j : d.Tags) : m j ∉ word i := by
    intro hh
    exact hbad j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_left _
        (List.mem_toFinset.mpr hh))⟩))
  have hS (j : d.Tags) : m j ∉ S₁ ∧ m j ∉ S₂ := by
    constructor
    · intro hh
      exact hbad j (Finset.mem_union_left _ (Finset.mem_union_left _ hh))
    · intro hh
      exact hbad j (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  have hSupp (i : d.Index) (j : d.Tags)
      {b : R_133 prm} (hb : b = a ∨ b = a ^ 2)
      (v : Unit × List prm.X) (hv : v ∈ supp b i) : m j ∉ v.2 := by
    intro hh
    have hh' : m j ∈ (supp b i).biUnion (fun w => w.2.toFinset) :=
      Finset.mem_biUnion.mpr ⟨v, hv, List.mem_toFinset.mpr hh⟩
    refine hbad j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, ?_⟩))
    rcases hb with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh')
    · exact Finset.mem_union_right _ hh'
  let P (i : d.Index) := word i ++ [m i.1]
  have hP (i j : d.Index) : P i <+: P j → i = j := by
    intro h
    obtain ⟨hw, ht⟩ := (marked_prefix_iff prm (hWord j i.1) (hWord i j.1)).mp h
    have he := hm ht
    obtain ⟨it, iw⟩ := i
    obtain ⟨jt, jw⟩ := j
    change it = jt at he
    subst jt
    have hww : iw.val = jw.val := Prod.ext (Subsingleton.elim _ _) hw
    exact congrArg (Sigma.mk it) (Subtype.ext hww)
  let F : SplitFrame (R := R_133 prm) (ι := d.Index) :=
    ⟨fun i => (S prm).pth () (P i), fun i => (S prm).pths () (P i), fun i j => by
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl]
        have hh := (S prm).pths_mul_pth_append (isPath prm () (P i)) []
        have ht : endp (sr prm) () (P i) = () := Subsingleton.elim _ _
        rw [ht] at hh
        simpa [S] using hh
      · rw [ite_eq_right h]
        exact (S prm).pths_mul_pth_eq_zero () (fun hp => h (hP i j hp))
          (fun hp => h (hP j i hp).symm)⟩
  have hgen (b : R_133 prm) (hb : b = a ∨ b = a ^ 2) :
      F.idempotent * b * F.idempotent =
        (F.scalarEnd d.basis (taggedCompression d.words (rep prm b))).val := by
    let A := taggedCompression d.words (rep prm b)
    have hEq : F.toMatrix b = F.toMatrix (F.scalarEnd d.basis A).val := by
      ext i j
      change F.proj i * b * F.incl j = F.proj i * (F.scalarEnd d.basis A).val * F.incl j
      rw [F.proj_scalarEnd_incl, d.tagged_entry]
      change (S prm).pths () (word i ++ [m i.1]) * b *
          (S prm).pth () (word j ++ [m j.1]) = _
      have hcomm : ∀ w, rep prm b * app prm (m j.1 :: w) = app prm (m j.1 :: w) * rep prm b := by
        rcases hb with rfl | rfl
        · exact hS₁ _ (hS j.1).1
        · exact hS₂ _ (hS j.1).2
      rw [marked_path_coeff prm b _ _ _ _ hcomm (hWord i j.1) (hSupp j i.1 hb)]
      by_cases ht : i.1 = j.1
      · simp only [ht, ite_true]
        have hi : i.2.val = ((), word i) := Prod.ext (Subsingleton.elim _ _) rfl
        have hj : j.2.val = ((), word j) := Prod.ext (Subsingleton.elim _ _) rfl
        rw [hi, hj]
        rfl
      · have hmne : m i.1 ≠ m j.1 := fun h => ht (hm h)
        rw [ite_eq_right hmne, ite_eq_right ht, map_zero]
    have hh := congrArg F.ofMatrix hEq
    rw [F.ofMatrix_toMatrix, F.ofMatrix_toMatrix, Corner.mul_val F.isIdempotent,
      Corner.val_mul F.isIdempotent] at hh
    exact hh
  refine ⟨F, hgen a (Or.inl rfl), ?_⟩
  simpa only [map_pow] using hgen (a ^ 2) (Or.inr rfl)

end MomentWordData

end DartLean.R_133
