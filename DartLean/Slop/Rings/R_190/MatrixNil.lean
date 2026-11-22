module

public import DartLean.Slop.Rings.R_190.Nil

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DartLean

variable {prm : R_190.Param}

/-! # `ker augQ_190` is **locally** nilpotent, and `Mₙ(ker augQ_190)` is nil

`isNilpotent_of_augQ_eq_zero_190` says every single element of `ker augQ_190` is nilpotent.  The
filtration `W_190 F K d` that proves it is uniform in the element: enlarging `F` and `K` (which
`exists_adm_190` always allows) puts any *finite* family of elements of the kernel into one and
the same `W_190 F K 1`, and `W_190_mul` then makes products of `d` of them land in `W_190 F K d`,
which is `⊥` for `d ≥ 2·(2ᴷ+2)+2`.

Consequently a square matrix over `ker augQ_190` is nilpotent: its entries all sit in one
`W_190 F K 1`, and every entry of `Aᵐ` is a sum of length-`m` products, hence lies in
`W_190 F K m`.  This is what turns Rowen's nil radical into `PROP_000022` for
`RING_000191 = M₂(R_190)` — no Morita/Levitzki theory needed. -/

/-- **One `(F, K)` for a whole finite set of elements.** -/
theorem exists_common_W_190 (s : Finset (R_190 prm)) :
    ∃ (F : Finset (RatFunc ℚ)) (K : ℕ), Adm_190 prm F K ∧
      ∀ y ∈ s, y - ιR_190 prm (augQ_190 prm y) ∈ W_190 prm F K 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨K, -, hA⟩ := exists_adm_190 prm {1} 1
      exact ⟨{1}, K, hA, by simp⟩
  | insert a s _ ih =>
      obtain ⟨F₁, K₁, hA₁, h₁⟩ := good_190 a
      obtain ⟨F₂, K₂, hA₂, h₂⟩ := ih
      obtain ⟨K, hKle, hA⟩ := exists_adm_190 prm (F₁ ∪ F₂) (max K₁ K₂)
      refine ⟨F₁ ∪ F₂, K, hA, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact W_190_mono prm Finset.subset_union_left
          (le_trans (le_max_left _ _) hKle) le_rfl h₁
      · exact W_190_mono prm Finset.subset_union_right
          (le_trans (le_max_right _ _) hKle) le_rfl (h₂ y hys)

/-- **A square matrix over `ker augQ_190` is nilpotent.** -/
theorem isNilpotent_matrix_of_augQ_eq_zero_190 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (R_190 prm)) (hA : ∀ i j, augQ_190 prm (A i j) = 0) : IsNilpotent A := by
  classical
  obtain ⟨F, K, hAdm, hW⟩ :=
    exists_common_W_190 (Finset.image (fun p : ι × ι => A p.1 p.2) Finset.univ)
  have hentry : ∀ i j, A i j ∈ W_190 prm F K 1 := by
    intro i j
    have hmem : A i j ∈ Finset.image (fun p : ι × ι => A p.1 p.2) Finset.univ :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
    have := hW _ hmem
    rwa [hA i j, map_zero, sub_zero] at this
  have hpow : ∀ m : ℕ, ∀ i j, (A ^ (m + 1)) i j ∈ W_190 prm F K (m + 1) := by
    intro m
    induction m with
    | zero => simpa using hentry
    | succ k ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        refine Submodule.sum_mem _ fun l _ => ?_
        have := W_190_mul hAdm (Nat.succ_le_succ (Nat.zero_le k)) le_rfl (ih i l) (hentry l j)
        exact this
  refine ⟨2 * (2 ^ K + 2) + 2, ?_⟩
  have h := hpow (2 * (2 ^ K + 2) + 1)
  rw [W_190_eq_bot prm hAdm.1 le_rfl] at h
  ext i j
  simpa using h i j

end DartLean
