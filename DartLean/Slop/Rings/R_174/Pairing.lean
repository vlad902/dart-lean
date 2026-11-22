module

public import DartLean.Slop.Endomorphism.EndFinsuppTranspose
public import DartLean.Slop.Rings.R_174.Def
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # The self-duality of `V = ℕ →₀ ℚ`, and the filtration behind `RCFM_ω(ℚ)`

`RCFM_ω(ℚ)` is the ring of **adjointable** operators on `V = ℕ →₀ ℚ` for the standard symmetric
pairing `⟨v, w⟩ = ∑ᵢ vᵢ wᵢ`: an endomorphism of `V` (equivalently, a column-finite matrix) is
row-finite exactly when its rows are again elements of `V`, i.e. when it has a transpose.

This file sets up the two structures that the Baer proof (`Splitting.lean`) runs on:

* the pairing `R_174.pair` and the annihilator operator `R_174.perp`, with the Galois-connection
  lemmas.  A subspace is **closed** when `perp (perp U) = U`; `R_174.perp_perp_perp` says every
  `perp` is closed, and `R_174.ker_eq_perp_rowSpace` says the kernel of a row-finite operator is
  the `perp` of its row space — hence closed.  These are the only two facts about closedness the
  Baer argument needs.
* the two-sided filtration `R_174.head k = {v | supp v ⊆ [0,k)}` and `R_174.tail k = {v | supp v ⊆
  [k,∞)}`, with `IsCompl (head k) (tail k)`.  `O'Meara`'s description of `R_174` in terms of this
  filtration — `f` is row-and-column-finite iff `∀ k, ∃ m, f (tail m) ≤ tail k` — is
  `R_174.mem_R_174Sub_of_tail`.
-/

namespace R_174

/-- The countable-dimensional `ℚ`-space `V` that `RCFM_ω(ℚ)` acts on. -/
abbrev VV := ℕ →₀ ℚ

/-! ### The standard pairing -/

/-- The standard symmetric bilinear pairing `⟨v, w⟩ = ∑ᵢ vᵢ wᵢ` on `V = ℕ →₀ ℚ`. -/
noncomputable def pair (v w : VV) : ℚ := ∑ i ∈ v.support, v i * w i

theorem pair_eq_sum {v : VV} (w : VV) {s : Finset ℕ} (hs : v.support ⊆ s) :
    pair v w = ∑ i ∈ s, v i * w i := by
  rw [pair]
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

theorem pair_comm (v w : VV) : pair v w = pair w v := by
  rw [pair_eq_sum w (Finset.subset_union_left (s₂ := w.support)),
    pair_eq_sum v (Finset.subset_union_right (s₁ := v.support))]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

@[simp] theorem pair_zero_left (w : VV) : pair 0 w = 0 := by simp [pair]

@[simp] theorem pair_zero_right (v : VV) : pair v 0 = 0 := by simp [pair]

theorem pair_add_left (v v' w : VV) : pair (v + v') w = pair v w + pair v' w := by
  have h₁ : (v + v').support ⊆ v.support ∪ v'.support := Finsupp.support_add
  rw [pair_eq_sum w h₁, pair_eq_sum w (Finset.subset_union_left (s₂ := v'.support)),
    pair_eq_sum w (Finset.subset_union_right (s₁ := v.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [add_mul]

theorem pair_smul_left (c : ℚ) (v w : VV) : pair (c • v) w = c * pair v w := by
  rw [pair_eq_sum w (Finsupp.support_smul (b := c) (g := v)), pair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

theorem pair_add_right (v w w' : VV) : pair v (w + w') = pair v w + pair v w' := by
  rw [pair_comm, pair_comm v w, pair_comm v w', pair_add_left]

theorem pair_smul_right (c : ℚ) (v w : VV) : pair v (c • w) = c * pair v w := by
  rw [pair_comm, pair_comm v w, pair_smul_left]

/-! ### Annihilators -/

/-- The annihilator `S^⊥ = {w | ∀ v ∈ S, ⟨v, w⟩ = 0}` of a set of vectors. -/
noncomputable def perpSet (S : Set VV) : Submodule ℚ VV where
  carrier := {w | ∀ v ∈ S, pair v w = 0}
  zero_mem' _ _ := pair_zero_right _
  add_mem' ha hb v hv := by rw [pair_add_right, ha v hv, hb v hv, add_zero]
  smul_mem' c _ ha v hv := by rw [pair_smul_right, ha v hv, mul_zero]

/-- The annihilator of a subspace. -/
noncomputable def perp (S : Submodule ℚ VV) : Submodule ℚ VV := perpSet (S : Set VV)

@[simp] theorem mem_perpSet {S : Set VV} {w : VV} :
    w ∈ perpSet S ↔ ∀ v ∈ S, pair v w = 0 := Iff.rfl

@[simp] theorem mem_perp {S : Submodule ℚ VV} {w : VV} :
    w ∈ perp S ↔ ∀ v ∈ S, pair v w = 0 := Iff.rfl

theorem perpSet_antitone {S T : Set VV} (h : S ⊆ T) : perpSet T ≤ perpSet S :=
  fun _ hw v hv => hw v (h hv)

theorem perp_antitone {S T : Submodule ℚ VV} (h : S ≤ T) : perp T ≤ perp S :=
  perpSet_antitone h

/-- `perpSet` only depends on the span. -/
theorem perpSet_span (S : Set VV) : perpSet (Submodule.span ℚ S : Set VV) = perpSet S := by
  refine le_antisymm (perpSet_antitone Submodule.subset_span) fun w hw => ?_
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hw x hx
  | zero => exact pair_zero_left w
  | add x y _ _ hx hy => rw [pair_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [pair_smul_left, hx, mul_zero]

/-- The Galois connection: `S ≤ T^⊥ ↔ T ≤ S^⊥`. -/
theorem le_perp_comm {S T : Submodule ℚ VV} : S ≤ perp T ↔ T ≤ perp S := by
  constructor <;>
  · intro h x hx y hy
    rw [pair_comm]
    exact h hy x hx

theorem le_perp_perp (S : Submodule ℚ VV) : S ≤ perp (perp S) :=
  le_perp_comm.mpr le_rfl

theorem perp_perp_perp (S : Submodule ℚ VV) : perp (perp (perp S)) = perp S :=
  le_antisymm (perp_antitone (le_perp_perp S)) (le_perp_perp (perp S))

/-- A subspace is **closed** when it is its own double annihilator. -/
def IsClosedSub (U : Submodule ℚ VV) : Prop := perp (perp U) = U

theorem isClosedSub_perp (S : Submodule ℚ VV) : IsClosedSub (perp S) := perp_perp_perp S

/-! ### The filtration -/

/-- `head k = {v | v i = 0 for all i ≥ k}`, a `k`-dimensional subspace. -/
noncomputable def head (k : ℕ) : Submodule ℚ VV := Finsupp.supported ℚ ℚ (Set.Iio k)

/-- `tail k = {v | v i = 0 for all i < k}`. -/
noncomputable def tail (k : ℕ) : Submodule ℚ VV := Finsupp.supported ℚ ℚ (Set.Ici k)

theorem mem_head {k : ℕ} {v : VV} : v ∈ head k ↔ ∀ i, k ≤ i → v i = 0 := by
  rw [head, Finsupp.mem_supported]
  constructor
  · intro h i hi
    by_contra hv
    exact absurd (h (Finsupp.mem_support_iff.mpr hv)) (by simpa using hi)
  · intro h i hi
    simp only [Set.mem_Iio]
    by_contra hle
    exact Finsupp.mem_support_iff.mp hi (h i (not_lt.mp hle))

theorem mem_tail {k : ℕ} {v : VV} : v ∈ tail k ↔ ∀ i, i < k → v i = 0 := by
  rw [tail, Finsupp.mem_supported]
  constructor
  · intro h i hi
    by_contra hv
    exact absurd (h (Finsupp.mem_support_iff.mpr hv)) (by simpa using hi)
  · intro h i hi
    simp only [Set.mem_Ici]
    by_contra hlt
    exact Finsupp.mem_support_iff.mp hi (h i (not_le.mp hlt))

theorem head_mono {k l : ℕ} (h : k ≤ l) : head k ≤ head l := fun _v hv =>
  mem_head.mpr fun i hi => mem_head.mp hv i (le_trans h hi)

theorem tail_anti {k l : ℕ} (h : k ≤ l) : tail l ≤ tail k := fun _v hv =>
  mem_tail.mpr fun i hi => mem_tail.mp hv i (lt_of_lt_of_le hi h)

@[simp] theorem tail_zero : tail 0 = ⊤ := by
  ext v; simp [mem_tail]

theorem disjoint_head_tail (k : ℕ) : Disjoint (head k) (tail k) := by
  rw [disjoint_iff_inf_le]
  intro v hv
  rw [Submodule.mem_bot]
  refine Finsupp.ext fun i => ?_
  rcases lt_or_ge i k with h | h
  · exact mem_tail.mp hv.2 i h
  · exact mem_head.mp hv.1 i h

theorem codisjoint_head_tail (k : ℕ) : Codisjoint (head k) (tail k) := by
  rw [codisjoint_iff, eq_top_iff]
  intro v _
  have hsplit : v.filter (· < k) + v.filter (fun i => ¬ i < k) = v :=
    Finsupp.filter_add_filter_not v _
  rw [← hsplit]
  refine Submodule.add_mem_sup ?_ ?_
  · refine mem_head.mpr fun i hi => ?_
    rw [Finsupp.filter_apply_neg _ _ (by omega)]
  · refine mem_tail.mpr fun i hi => ?_
    rw [Finsupp.filter_apply_neg _ _ (by simpa using hi)]

theorem isCompl_head_tail (k : ℕ) : IsCompl (head k) (tail k) :=
  ⟨disjoint_head_tail k, codisjoint_head_tail k⟩

/-- Every vector sits in some `head N`. -/
theorem exists_mem_head (v : VV) : ∃ N, v ∈ head N := by
  classical
  refine ⟨(v.support.sup id) + 1, mem_head.mpr fun i hi => ?_⟩
  by_contra hv
  have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hv)
  simp only [id_eq] at this
  omega

/-- Every finitely generated subspace sits in some `head N`. -/
theorem exists_le_head {M : Submodule ℚ VV} (hM : M.FG) : ∃ N, M ≤ head N := by
  classical
  obtain ⟨s, hs⟩ := hM
  obtain ⟨N, hN⟩ : ∃ N, ∀ v ∈ s, v ∈ head N := by
    refine ⟨(s.sup fun v => (v.support.sup id) + 1), fun v hv => mem_head.mpr fun i hi => ?_⟩
    by_contra hvi
    have h1 := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hvi)
    have h2 := Finset.le_sup (f := fun v : VV => (v.support.sup id) + 1) hv
    simp only [id] at h1
    omega
  exact ⟨N, hs ▸ Submodule.span_le.mpr fun v hv => hN v hv⟩

theorem head_fg (k : ℕ) : (head k).FG := by
  classical
  refine ⟨(Finset.range k).image (fun i => Finsupp.single i (1 : ℚ)), le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro v hv
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    exact mem_head.mpr fun j hj => Finsupp.single_eq_of_ne (by omega)
  · intro v hv
    have hsub : v.support ⊆ Finset.range k := by
      intro i hi
      simp only [Finset.mem_range]
      by_contra hk
      exact Finsupp.mem_support_iff.mp hi (mem_head.mp hv i (not_lt.mp hk))
    rw [← Finsupp.sum_single v, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← Finsupp.smul_single_one i (v i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (by simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
          exact ⟨i, by simpa using hsub hi, rfl⟩))

instance finite_head (k : ℕ) : Module.Finite ℚ (head k) :=
  Module.Finite.iff_fg.mpr (head_fg k)

theorem pair_eq_zero_of_tail_head {k : ℕ} {v w : VV} (hv : v ∈ tail k) (hw : w ∈ head k) :
    pair v w = 0 := by
  rw [pair]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : k ≤ i := by
    by_contra hlt
    exact Finsupp.mem_support_iff.mp hi (mem_tail.mp hv i (not_le.mp hlt))
  rw [mem_head.mp hw i hik, mul_zero]

/-! ### Rows, kernels, and closedness -/

/-- The application of a matrix, read through the pairing: `(f v) i = ⟨v, row i of f⟩`. -/
theorem apply_eq_pair_row (f : Module.End ℚ VV) (hf : RowFinite f) (v : VV) (i : ℕ) :
    f v i = pair v (row f hf i) := by
  classical
  rw [apply_eq_sum f v, Finsupp.sum, Finsupp.finsetSum_apply, pair]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, row_apply, entry_def]

/-- The row space of a row-finite matrix. -/
noncomputable def rowSpace (f : Module.End ℚ VV) (hf : RowFinite f) : Submodule ℚ VV :=
  Submodule.span ℚ (Set.range (row f hf))

/-- **The kernel of a row-finite operator is the annihilator of its row space** — in particular
it is a closed subspace. -/
theorem ker_eq_perp_rowSpace (f : Module.End ℚ VV) (hf : RowFinite f) :
    LinearMap.ker f = perp (rowSpace f hf) := by
  have hspan : perp (rowSpace f hf) = perpSet (Set.range (row f hf)) := by
    rw [perp, rowSpace, perpSet_span]
  rw [hspan]
  ext v
  rw [LinearMap.mem_ker, mem_perpSet]
  constructor
  · rintro hv u ⟨i, rfl⟩
    rw [pair_comm, ← apply_eq_pair_row f hf v i]
    simp [hv]
  · intro hv
    refine Finsupp.ext fun i => ?_
    rw [apply_eq_pair_row f hf v i, Finsupp.zero_apply, pair_comm]
    exact hv _ ⟨i, rfl⟩

theorem isClosedSub_ker (f : Module.End ℚ VV) (hf : RowFinite f) :
    IsClosedSub (LinearMap.ker f) := by
  rw [ker_eq_perp_rowSpace f hf]; exact isClosedSub_perp _

/-! ### Membership in `R_174` from the filtration -/

/-- **The converse description**: a row-and-column-finite matrix eventually pushes tails into
tails.  Together with `mem_R_174Sub_of_tail` this is O'Meara's model
`B(R) ≅ {x | ∀ k, ∃ m, x (Vₘ) ⊆ V_k}` of `R_174`. -/
theorem exists_tail_map {f : Module.End ℚ VV} (hf : f ∈ R_174Sub) (k : ℕ) :
    ∃ m : ℕ, ∀ v ∈ tail m, f v ∈ tail k := by
  classical
  have hrows : (Submodule.span ℚ ((fun i => row f hf i) '' (Set.Iio k))).FG :=
    Submodule.fg_span ((Set.finite_Iio k).image _)
  obtain ⟨N, hN⟩ := exists_le_head hrows
  refine ⟨N, fun v hv => mem_tail.mpr fun i hi => ?_⟩
  have hrow : row f hf i ∈ head N :=
    hN (Submodule.subset_span ⟨i, hi, rfl⟩)
  rw [apply_eq_pair_row f hf v i]
  exact pair_eq_zero_of_tail_head hv hrow


/-- **O'Meara's description of `R_174`**: an endomorphism that eventually pushes tails into tails
is row-finite, hence lies in `R_174Sub`. -/
theorem mem_R_174Sub_of_tail {f : Module.End ℚ VV}
    (h : ∀ k : ℕ, ∃ m : ℕ, ∀ v ∈ tail m, f v ∈ tail k) : f ∈ R_174Sub := by
  intro i
  obtain ⟨m, hm⟩ := h (i + 1)
  refine Set.Finite.subset (Set.finite_Iio m) fun j hj => ?_
  simp only [Set.mem_Iio]
  by_contra hle
  refine hj ?_
  have hmem : (Finsupp.single j (1 : ℚ)) ∈ tail m :=
    mem_tail.mpr fun l hl => Finsupp.single_eq_of_ne (by omega)
  rw [entry_def]
  exact mem_tail.mp (hm _ hmem) i (by omega)

end R_174

end DartLean
