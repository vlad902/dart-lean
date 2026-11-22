module

public import DartLean.Slop.Endomorphism.EndFinsupp

@[expose] public section

namespace DartLean

/-! # Transposition of `ω × ω` matrices, and the rings it makes involutive

`Module.End K (ι →₀ K)` is the ring of **column-finite** matrices, and transposition does *not*
preserve it: the transpose of a column-finite matrix is row-finite.  But on any subring whose
elements are row-finite *and* which is closed under transposition, `f ↦ fᵀ` is an involutive
anti-automorphism, i.e. a `StarRing` — DART's `PROP_000163`.

This is the reason `RCFM_ω(K)` (`RING_000174`) and `K + FM_ω(K)` (`RING_000173`) are involutive
while `CFM_ω(K)` (`RING_000015`) is not.

Contents:

* `EndFinsupp.RowFinite f` — every row of `f` has finitely many nonzero entries.
* `EndFinsupp.row f hf i` — row `i` of `f`, as a `Finsupp`.
* `EndFinsupp.transpose f hf` — the transposed endomorphism, `fᵀ (e_j) = ` row `j` of `f`, with
  `entry_transpose : entry fᵀ i j = entry f j i`.
* `EndFinsupp.transpose_mul` (`(fg)ᵀ = gᵀfᵀ`), `transpose_add`, `transpose_one`,
  `transpose_involutive`, and `rowFinite_transpose` (the transpose of anything is row-finite,
  because the columns of an endomorphism of `ι →₀ K` are automatically finite).
* `EndFinsupp.starRingOfTransposeStable` — the packaged `StarRing` for a transpose-stable
  subalgebra of row-finite matrices.
-/

namespace EndFinsupp

variable {K ι : Type*} [CommRing K]

/-! ### Reading an endomorphism off its entries -/

/-- Two endomorphisms of `ι →₀ K` agreeing on the basis vectors are equal. -/
theorem ext_of_single {f g : Module.End K (ι →₀ K)}
    (h : ∀ j, f (Finsupp.single j (1 : K)) = g (Finsupp.single j 1)) : f = g := by
  refine Finsupp.lhom_ext' fun a => LinearMap.ext fun c => ?_
  change f (Finsupp.single a c) = g (Finsupp.single a c)
  rw [← Finsupp.smul_single_one a c, map_smul, map_smul, h a]

/-- Two endomorphisms of `ι →₀ K` with the same entries are equal. -/
theorem ext_of_entry {f g : Module.End K (ι →₀ K)} (h : ∀ i j, entry f i j = entry g i j) :
    f = g :=
  ext_of_single fun j => Finsupp.ext fun i => h i j

/-- The expansion of `f v` over the basis: only the columns of `f` in `v.support` contribute. -/
theorem apply_eq_sum (f : Module.End K (ι →₀ K)) (v : ι →₀ K) :
    f v = v.sum fun j c => c • f (Finsupp.single j (1 : K)) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finsupp.smul_single_one j (v j), map_smul]

/-- **The matrix product, entrywise.** -/
theorem entry_mul (f g : Module.End K (ι →₀ K)) (i j : ι) :
    entry (f * g) i j = (g (Finsupp.single j (1 : K))).sum fun k c => c * entry f i k := by
  rw [entry_def, mul_apply_eq_comp, apply_eq_sum f (g (Finsupp.single j 1)), Finsupp.sum,
    Finsupp.sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun k _ => rfl

/-! ### Rows and the transpose -/

/-- `f` is *row-finite*: each row has only finitely many nonzero entries. -/
def RowFinite (f : Module.End K (ι →₀ K)) : Prop := ∀ i : ι, {j : ι | entry f i j ≠ 0}.Finite

/-- Row `i` of a row-finite `f`, as a finitely supported vector. -/
noncomputable def row (f : Module.End K (ι →₀ K)) (hf : RowFinite f) (i : ι) : ι →₀ K :=
  letI := Classical.decEq ι
  Finsupp.onFinset (hf i).toFinset (fun j => entry f i j) fun _j hj =>
    (Set.Finite.mem_toFinset _).mpr hj

@[simp] theorem row_apply (f : Module.End K (ι →₀ K)) (hf : RowFinite f) (i j : ι) :
    row f hf i j = entry f i j := rfl

/-- The transpose of a row-finite endomorphism: its `j`-th column is the `j`-th row of `f`. -/
noncomputable def transpose (f : Module.End K (ι →₀ K)) (hf : RowFinite f) :
    Module.End K (ι →₀ K) :=
  Finsupp.linearCombination K (row f hf)

@[simp] theorem transpose_single (f : Module.End K (ι →₀ K)) (hf : RowFinite f) (j : ι) :
    transpose f hf (Finsupp.single j (1 : K)) = row f hf j := by
  rw [transpose, Finsupp.linearCombination_single, one_smul]

@[simp] theorem entry_transpose (f : Module.End K (ι →₀ K)) (hf : RowFinite f) (i j : ι) :
    entry (transpose f hf) i j = entry f j i := by
  rw [entry_def, transpose_single, row_apply]

/-- The transpose of anything is row-finite: its rows are the columns of `f`, and the columns of
an endomorphism of `ι →₀ K` are finitely supported by construction. -/
theorem rowFinite_transpose (f : Module.End K (ι →₀ K)) (hf : RowFinite f) :
    RowFinite (transpose f hf) := by
  intro i
  refine Set.Finite.subset (f (Finsupp.single i (1 : K))).support.finite_toSet ?_
  intro j hj
  rw [Set.mem_ofPred_eq, entry_transpose] at hj
  exact Finsupp.mem_support_iff.mpr hj

theorem transpose_involutive (f : Module.End K (ι →₀ K)) (hf : RowFinite f) :
    transpose (transpose f hf) (rowFinite_transpose f hf) = f :=
  ext_of_entry fun i j => by rw [entry_transpose, entry_transpose]

theorem transpose_add (f g : Module.End K (ι →₀ K)) (hf : RowFinite f) (hg : RowFinite g)
    (hfg : RowFinite (f + g)) :
    transpose (f + g) hfg = transpose f hf + transpose g hg :=
  ext_of_entry fun i j => by
    have h1 : entry (f + g) j i = entry f j i + entry g j i := rfl
    have h2 : entry (transpose f hf + transpose g hg) i j
        = entry (transpose f hf) i j + entry (transpose g hg) i j := rfl
    rw [entry_transpose, h1, h2, entry_transpose, entry_transpose]

theorem transpose_mul (f g : Module.End K (ι →₀ K)) (hf : RowFinite f) (hg : RowFinite g)
    (hfg : RowFinite (f * g)) :
    transpose (f * g) hfg = transpose g hg * transpose f hf := by
  classical
  refine ext_of_entry fun i j => ?_
  rw [entry_transpose, entry_mul, entry_mul]
  set S := (g (Finsupp.single i (1 : K))).support with hSdef
  set T := ((transpose f hf) (Finsupp.single j (1 : K))).support with hTdef
  have hLHS : ((g (Finsupp.single i (1 : K))).sum fun k c => c * entry f j k)
      = ∑ k ∈ S ∪ T, entry g k i * entry f j k := by
    rw [Finsupp.sum]
    change (∑ k ∈ S, entry g k i * entry f j k) = _
    refine Finset.sum_subset Finset.subset_union_left fun k _ hk => ?_
    have hz : entry g k i = 0 := by
      by_contra hne
      exact hk (Finsupp.mem_support_iff.mpr hne)
    rw [hz, zero_mul]
  have hRHS : (((transpose f hf) (Finsupp.single j (1 : K))).sum
        fun k c => c * entry (transpose g hg) i k)
      = ∑ k ∈ S ∪ T, entry g k i * entry f j k := by
    rw [Finsupp.sum]
    have hterm : ∀ k ∈ T,
        ((transpose f hf) (Finsupp.single j (1 : K))) k * entry (transpose g hg) i k
          = entry g k i * entry f j k := by
      intro k _
      rw [transpose_single, row_apply, entry_transpose]
      exact mul_comm _ _
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
    have hz : entry f j k = 0 := by
      by_contra hne
      refine hk (Finsupp.mem_support_iff.mpr ?_)
      rw [transpose_single, row_apply]
      exact hne
    rw [hz, mul_zero]
  rw [hLHS, hRHS]

theorem rowFinite_one : RowFinite (1 : Module.End K (ι →₀ K)) := by
  classical
  intro i
  refine Set.Finite.subset (Set.finite_singleton i) ?_
  intro j hj
  rw [Set.mem_ofPred_eq, entry_def, one_apply_eq_self] at hj
  by_contra hne
  exact hj (Finsupp.single_eq_of_ne (Ne.symm hne))

theorem transpose_one (h : RowFinite (1 : Module.End K (ι →₀ K))) :
    transpose (1 : Module.End K (ι →₀ K)) h = 1 :=
  ext_of_entry fun i j => by
    classical
    rw [entry_transpose, entry_def, entry_def, one_apply_eq_self, one_apply_eq_self,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · rw [hij]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

/-! ### The packaged `StarRing` -/

/-- **Transposition makes a transpose-stable subalgebra of row-finite matrices involutive.** -/
@[instance_reducible]
noncomputable def starRingOfTransposeStable
    (S : Subalgebra K (Module.End K (ι →₀ K)))
    (hrow : ∀ f ∈ S, RowFinite f)
    (hstab : ∀ (f : Module.End K (ι →₀ K)) (hfS : f ∈ S), transpose f (hrow f hfS) ∈ S) :
    StarRing ↥S where
  star x := ⟨transpose (x : Module.End K (ι →₀ K)) (hrow _ x.property), hstab _ x.property⟩
  star_involutive x := Subtype.ext (transpose_involutive _ (hrow _ x.property))
  star_mul x y := Subtype.ext (transpose_mul _ _ (hrow _ x.property) (hrow _ y.property) (hrow _ (x * y).property))
  star_add x y := Subtype.ext (transpose_add _ _ (hrow _ x.property) (hrow _ y.property) (hrow _ (x + y).property))

end EndFinsupp

end DartLean
