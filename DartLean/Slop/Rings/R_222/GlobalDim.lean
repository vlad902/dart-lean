module

public import DartLean.Slop.Rings.R_222.P_70
public import DartLean.Slop.Rings.R_222.P_87
public import DartLean.Slop.Dimension.AuslanderFiltration
public import DartLean.Slop.Rings.R_222.Entries
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

namespace DartLean

open EndFinsupp CategoryTheory

/-! # `RING_000222` has left global dimension `2`

`R = ℚ·1 + I`.  Write `Iₙ` for the left ideal of elements whose rows `≥ n` vanish.

* **A left ideal `K ⊆ Iₙ` is projective.**  Let `Xᵢ ⊆ ℚ^ℕ` be the space of `i`-th rows of
  elements of `K`; then `X₀ ⊇ X₁ ⊇ ⋯ ⊇ Xₙ = 0` (`E_{i,i+1}` moves row `i+1` to row `i`) and
  `e_i ⊗ w ∈ K` for `w ∈ Xᵢ`.  Take a basis `S` of `X₀` adapted to the chain (`Xₖ` is spanned by
  the `b ∈ S` of level `ℓ b ≥ k`).  Then `K` is a retract of the free module on `S`:
  `b ↦ e_{ℓ b} ⊗ b`, with section `y ↦ (∑ᵢ cᵢ(b) E_{i, ℓ b})_b`, `cᵢ(b)` the `b`-coordinate of
  row `i` of `y`.  (Left multiplication by `r` acts on the rows of `y` by the matrix of `r`, which
  matches `r · E_{m, ℓ} = ∑ᵢ r_{im} E_{i, ℓ}`.)
* **Every left ideal `L ⊆ I` has `pd ≤ 1`**: it is the union of the chain of projective left
  ideals `L ∩ Iₙ` (Auslander's lemma).
* **Every left ideal `L ⊄ I` is finitely generated**, hence projective (`R` is left
  semihereditary): rescale some `x ∈ L` to `x = 1 + A`, `A` with rows `≥ m` zero; every `y` with
  columns `< m` zero satisfies `y = y x ∈ L`, so `L = R f + (L ∩ {columns ≥ m zero})` with
  `f = diag(0, …, 0, 1, 1, …)`, and the second summand is finite dimensional over `ℚ`.
* The left ideal `I` is not projective (`R_222.P70L.not_projective_Iid`).

Hence `gl.dim_left R = 2`. -/

/-! ### Linear algebra: a basis adapted to a finite chain -/

/-- A finite descending chain of subspaces `X 0 ⊇ X 1 ⊇ ⋯ ⊇ X n = 0` has an adapted linearly
independent set: `X k` is spanned by the elements of `s` of level `≥ k`. -/
theorem exists_chain_linearIndepOn_222 {V : Type*} [AddCommGroup V] [Module ℚ V] (n : ℕ) :
    ∀ X : ℕ → Submodule ℚ V, Antitone X → X n = ⊥ →
      ∃ s : Set V, LinearIndepOn ℚ id s ∧ ∃ lev : V → ℕ,
        ∀ k, X k = Submodule.span ℚ {v | v ∈ s ∧ k ≤ lev v} := by
  classical
  induction n with
  | zero =>
    intro X hX h0
    refine ⟨∅, linearIndepOn_empty ℚ id, fun _ => 0, fun k => ?_⟩
    simp only [Set.mem_empty_iff_false, false_and, Set.ofPred_false, Submodule.span_empty]
    exact eq_bot_iff.mpr (h0 ▸ hX (Nat.zero_le k))
  | succ n ih =>
    intro X hX h0
    obtain ⟨s', hs', lev', hX'⟩ := ih (fun k => X (k + 1)) (fun a b h => hX (by omega)) h0
    have hsub : s' ⊆ (X 0 : Set V) := by
      intro v hv
      have : v ∈ X (0 + 1) := by
        rw [hX' 0]
        exact Submodule.subset_span ⟨hv, Nat.zero_le _⟩
      exact hX (Nat.zero_le 1) this
    refine ⟨hs'.extend hsub, hs'.linearIndepOn_extend hsub,
      fun v => if v ∈ s' then lev' v + 1 else 0, fun k => ?_⟩
    cases k with
    | zero =>
      have : {v | v ∈ hs'.extend hsub ∧ 0 ≤ (if v ∈ s' then lev' v + 1 else 0)} =
          hs'.extend hsub := by
        ext v
        simp
      rw [this, hs'.span_extend_eq_span hsub, Submodule.span_eq]
    | succ k =>
      rw [hX' k]
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hv, hk⟩
        exact ⟨hs'.subset_extend hsub hv, by rw [ite_eq_left hv]; omega⟩
      · rintro ⟨hv, hk⟩
        split_ifs at hk with h
        · exact ⟨h, by omega⟩
        · omega

namespace R_222.GD


/-! ### Rows -/

/-- `x` has all rows `≥ k` equal to zero. -/
def RowsFrom (k : ℕ) (x : R_222) : Prop := ∀ i, k ≤ i → ∀ j, e x i j = 0

/-- The `i`-th row of `x`, as a `ℚ`-linear map `R_222 → ℚ^ℕ`. -/
noncomputable def rowL (i : ℕ) : R_222 →ₗ[ℚ] (ℕ → ℚ) where
  toFun y j := e y i j
  map_add' x y := funext fun j => e_add x y i j
  map_smul' q x := funext fun j => e_smul q x i j

theorem rowL_apply (i : ℕ) (y : R_222) (j : ℕ) : rowL i y j = e y i j := rfl

theorem e_E' (i l a j : ℕ) : e (E i l) a j = if i ≤ l ∧ a = i ∧ j = l then 1 else 0 := by
  by_cases h : i ≤ l
  · rw [e_E h]
    by_cases h1 : a = i <;> by_cases h2 : j = l <;> simp [h, h1, h2]
  · rw [E, dite_eq_right h, e_zero, ite_eq_right (fun h' => h h'.1)]

/-- `E_{il} y` is row `l` of `y` moved to row `i`. -/
theorem e_E_mul {i l : ℕ} (h : i ≤ l) (y : R_222) (a j : ℕ) :
    e (E i l * y) a j = if a = i then e y l j else 0 := by
  rw [e_mul]
  by_cases hlj : l ≤ j
  · rw [Finset.sum_eq_single l]
    · rw [e_E h]; split_ifs <;> simp_all
    · intro k _ hk
      rw [e_E h, ite_eq_right (fun h' => hk h'.2), zero_mul]
    · intro hl
      exact absurd (Finset.mem_range.mpr (by omega)) hl
  · rw [e_eq_zero_of_lt y (by omega : j < l), ite_self]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [e_E h, ite_eq_right (fun h' => by omega), zero_mul]

theorem e_smul_E (q : ℚ) (i l a j : ℕ) :
    e (q • E i l) a j = if i ≤ l ∧ a = i ∧ j = l then q else 0 := by
  rw [e_smul, e_E']
  split_ifs <;> simp

/-- Column `m` of `r`, moved to column `l`. -/
theorem mul_E_eq_sum {m l n : ℕ} (hml : m ≤ l) (hmn : m < n) (r : R_222) :
    r * E m l = ∑ i ∈ Finset.range n, e r i m • E i l := by
  refine ext222 fun a j => ?_
  rw [e_sum]
  simp only [e_smul_E]
  rw [e_mul]
  by_cases hj : j = l
  · subst hj
    rw [Finset.sum_eq_single m, e_E hml, ite_eq_left ⟨rfl, rfl⟩, mul_one]
    · by_cases ha : a < n ∧ a ≤ j
      · rw [Finset.sum_eq_single a]
        · rw [ite_eq_left ⟨ha.2, rfl, rfl⟩]
        · intro b _ hb
          rw [ite_eq_right (fun h => hb h.2.1.symm)]
        · intro h
          exact absurd (Finset.mem_range.mpr ha.1) h
      · rw [e_eq_zero_of_lt r (by omega : m < a)]
        refine (Finset.sum_eq_zero fun b hb => ?_).symm
        split_ifs with h
        · obtain ⟨h1, rfl, -⟩ := h
          exact absurd ⟨Finset.mem_range.mp hb, h1⟩ ha
        · rfl
    · intro k _ hk
      rw [e_E hml, ite_eq_right (fun h => hk h.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero fun k _ => by rw [e_E' , ite_eq_right (fun h => hj h.2.2), mul_zero]]
    exact (Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => hj h.2.2)).symm

/-- Rows of `r y` for `y` with rows `≥ n` zero. -/
theorem rowL_mul {n : ℕ} {y : R_222} (hy : RowsFrom n y) (r : R_222) (a : ℕ) :
    rowL a (r * y) = ∑ m ∈ Finset.range n, e r a m • rowL m y := by
  funext j
  rw [rowL_apply, e_mul, Finset.sum_apply]
  simp only [Pi.smul_apply, rowL_apply, smul_eq_mul]
  have h1 : ∀ k ∈ Finset.range (max (j + 1) n), k ∉ Finset.range (j + 1) →
      e r a k * e y k j = 0 := fun k _ hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [e_eq_zero_of_lt y (by omega : j < k), mul_zero]
  have h2 : ∀ k ∈ Finset.range (max (j + 1) n), k ∉ Finset.range n →
      e r a k * e y k j = 0 := fun k _ hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [hy k hk j, mul_zero]
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) h1,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) h2]

/-! ### Left ideals inside `Iₙ` are projective -/

section Proj

variable (K : Ideal R_222) (n : ℕ) (hK : ∀ y ∈ K, RowsFrom n y)

/-- The space of `i`-th rows of elements of `K`. -/
noncomputable def X (i : ℕ) : Submodule ℚ (ℕ → ℚ) := (K.restrictScalars ℚ).map (rowL i)

theorem X_antitone : Antitone (X K) := by
  refine antitone_nat_of_succ_le fun i w hw => ?_
  obtain ⟨y, hy, rfl⟩ := hw
  refine ⟨E i (i + 1) * y, K.mul_mem_left _ hy, funext fun j => ?_⟩
  rw [rowL_apply, rowL_apply, e_E_mul (by omega), ite_eq_left rfl]

include hK in
theorem X_n : X K n = ⊥ := by
  refine eq_bot_iff.mpr fun w hw => ?_
  obtain ⟨y, hy, rfl⟩ := hw
  exact (Submodule.mem_bot ℚ).mpr (funext fun j => hK y hy n le_rfl j)

include hK in
/-- **A left ideal of `R_222` all of whose elements have rows `≥ n` zero is projective.** -/
theorem projective_of_rowsFrom : Module.Projective R_222 K := by
  classical
  obtain ⟨s, hs, lev, hXs⟩ := exists_chain_linearIndepOn_222 n (X K) (X_antitone K) (X_n K n hK)
  set B := Module.Basis.extend hs with hB
  -- the coordinates of row `m` of `y ∈ K` live on the elements of `s` of level `≥ m`
  have K1 : ∀ y ∈ K, ∀ m b, B.repr (rowL m y) b ≠ 0 → (b : ℕ → ℚ) ∈ s ∧ m ≤ lev b := by
    intro y hy m b hb
    have hmem : rowL m y ∈ Submodule.span ℚ
        (B '' {b | (b : ℕ → ℚ) ∈ s ∧ m ≤ lev b}) := by
      have : B '' {b | (b : ℕ → ℚ) ∈ s ∧ m ≤ lev b} = {v | v ∈ s ∧ m ≤ lev v} := by
        ext v
        simp only [Set.mem_image]
        constructor
        · rintro ⟨b, hb, rfl⟩
          rw [show B b = (b : ℕ → ℚ) from Module.Basis.extend_apply_self hs b]
          exact hb
        · intro hv
          exact ⟨⟨v, Module.Basis.subset_extend hs hv.1⟩, hv,
            Module.Basis.extend_apply_self hs _⟩
      rw [this, ← hXs m]
      exact ⟨y, hy, rfl⟩
    exact B.repr_support_subset_of_mem_span _ hmem (Finsupp.mem_support_iff.mpr hb)
  -- each `b ∈ s` is a row of some element of `K`
  have hex : ∀ v : ℕ → ℚ, v ∈ s → ∃ y ∈ K, rowL (lev v) y = v := by
    intro v hv
    have : v ∈ X K (lev v) := by
      rw [hXs]
      exact Submodule.subset_span ⟨hv, le_rfl⟩
    obtain ⟨y, hy, h⟩ := this
    exact ⟨y, hy, h⟩
  -- the generator `e_{ℓ b} ⊗ b`
  let G : (hs.extend (Set.subset_univ s)) → R_222 := fun b =>
    if h : (b : ℕ → ℚ) ∈ s then E (lev b) (lev b) * (hex b h).choose else 0
  have hG : ∀ b, G b ∈ K := by
    intro b
    simp only [G]
    split_ifs with h
    · exact K.mul_mem_left _ (hex b h).choose_spec.1
    · exact zero_mem _
  have hEG : ∀ b : hs.extend (Set.subset_univ s), (b : ℕ → ℚ) ∈ s → ∀ i, i ≤ lev b → ∀ a j,
      e (E i (lev b) * G b) a j = if a = i then (b : ℕ → ℚ) j else 0 := by
    intro b hb i hi a j
    simp only [G, dite_eq_left hb]
    rw [← mul_assoc, E_mul_E hi le_rfl, ite_eq_left rfl, e_E_mul hi]
    congr 1
    rw [← rowL_apply, (hex b hb).choose_spec.2]
  -- the coefficient of `b` in the section
  let coef : K → (hs.extend (Set.subset_univ s)) → R_222 := fun y b =>
    ∑ i ∈ Finset.range n, B.repr (rowL i y) b • E i (lev b)
  let S : K → Finset (hs.extend (Set.subset_univ s)) := fun y =>
    (Finset.range n).biUnion fun i => (B.repr (rowL i y)).support
  have hcoef : ∀ y b, coef y b ≠ 0 → b ∈ S y := by
    intro y b h
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr fun h0 => hne ?_⟩
    rw [h0, zero_smul]
  let σ : K →ₗ[R_222] (hs.extend (Set.subset_univ s) →₀ R_222) :=
    { toFun := fun y => Finsupp.onFinset (S y) (coef y) (hcoef y)
      map_add' := fun y z => by
        ext b
        simp only [Finsupp.onFinset_apply, Finsupp.add_apply, coef, Submodule.coe_add, map_add,
          Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        ext b
        simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, RingHom.id_apply, smul_eq_mul,
          coef, Submodule.coe_smul]
        rw [Finset.mul_sum]
        have hrow : ∀ i, B.repr (rowL i (r * y)) b =
            ∑ m ∈ Finset.range n, e r i m * B.repr (rowL m y) b := by
          intro i
          rw [rowL_mul (hK y y.property) r i, map_sum, Finsupp.finsetSum_apply]
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        simp only [hrow, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [mul_smul_comm]
        by_cases hc : B.repr (rowL m y) b = 0
        · simp [hc]
        · have hml := (K1 y y.property m b hc).2
          rw [mul_E_eq_sum hml (Finset.mem_range.mp hm) r, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm] }
  let φ : (hs.extend (Set.subset_univ s) →₀ R_222) →ₗ[R_222] K :=
    Finsupp.linearCombination R_222 fun b => (⟨G b, hG b⟩ : K)
  refine Module.Projective.of_split σ φ (LinearMap.ext fun y => Subtype.ext ?_)
  refine ext222 fun a j => ?_
  change e ((Finsupp.linearCombination R_222 fun b => (⟨G b, hG b⟩ : K))
    (Finsupp.onFinset (S y) (coef y) (hcoef y)) : R_222) a j = e y a j
  rw [Finsupp.linearCombination_apply,
    Finsupp.onFinset_sum (g := fun b (r : R_222) => r • (⟨G b, hG b⟩ : K)) (hcoef y)
      (fun b => zero_smul _ _),
    Submodule.coe_sum, e_sum]
  simp only [Submodule.coe_smul, smul_eq_mul, coef, Finset.sum_mul, smul_mul_assoc, e_sum,
    e_smul]
  -- each term is `c_i(b) [a = i] b_j`
  have hterm : ∀ b ∈ S y, ∀ i ∈ Finset.range n,
      B.repr (rowL i y) b * e (E i (lev b) * G b) a j =
        if a = i then B.repr (rowL i y) b * (b : ℕ → ℚ) j else 0 := by
    intro b _ i _
    by_cases hc : B.repr (rowL i y) b = 0
    · simp [hc]
    · obtain ⟨hbs, hil⟩ := K1 y y.property i b hc
      rw [hEG b hbs i hil a j]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl (hterm b hb)]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  by_cases ha : a < n
  · simp only [ha, ite_true]
    have hsupp : (B.repr (rowL a y)).support ⊆ S y :=
      Finset.subset_biUnion_of_mem (fun i => (B.repr (rowL i y)).support)
        (Finset.mem_range.mpr ha)
    have htot := B.linearCombination_repr (rowL a y)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsupp
      (fun i (c : ℚ) => c • B i) (fun _ _ => zero_smul _ _)] at htot
    have := congrFun htot j
    rw [Finset.sum_apply] at this
    have hBx : ∀ x, B x = (x : ℕ → ℚ) := fun x => Module.Basis.extend_apply_self hs x
    simp only [Pi.smul_apply, smul_eq_mul, hBx] at this
    rw [this, rowL_apply]
  · simp only [ha, ite_false, Finset.sum_const_zero]
    exact (hK y y.property a (not_lt.mp ha) j).symm

end Proj

/-! ### `pd ≤ 1` for left ideals inside `I` -/

/-- The left ideal `Iₙ` of elements whose rows `≥ n` vanish. -/
noncomputable def In (n : ℕ) : Ideal R_222 where
  carrier := {x | RowsFrom n x}
  add_mem' hx hy i hi j := by rw [e_add, hx i hi j, hy i hi j, add_zero]
  zero_mem' i _ j := e_zero i j
  smul_mem' r x hx i hi j := by
    rw [smul_eq_mul, e_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < i
    · rw [e_eq_zero_of_lt r hk, zero_mul]
    · rw [hx k (by omega) j, mul_zero]

theorem mem_In {n : ℕ} {x : R_222} : x ∈ In n ↔ RowsFrom n x := Iff.rfl

theorem In_mono : Monotone In := fun _ _ h _ hx i hi j => hx i (h.trans hi) j

theorem projective_inf_In (L : Ideal R_222) (n : ℕ) :
    Module.Projective R_222 ↥(L ⊓ In n) :=
  projective_of_rowsFrom (L ⊓ In n) n fun _ hy => hy.2

/-- **A left ideal all of whose elements have eventually-zero rows has `pd ≤ 1`**: it is the union
of the chain of projective left ideals `L ∩ Iₙ`. -/
theorem hasPDLE_one_of_le (L : Ideal R_222) (hL : ∀ x ∈ L, ∃ n, RowsFrom n x) :
    HasProjectiveDimensionLE (ModuleCat.of R_222 L) 1 := by
  let N : ℕ → Submodule R_222 ↥L := fun k => Submodule.comap (Submodule.subtype L) (L ⊓ In k)
  have hNproj : ∀ k, Module.Projective R_222 ↥(N k) := fun k => by
    have := projective_inf_In L k
    let eq : ↥(L ⊓ In k) ≃ₗ[R_222] ↥(N k) :=
      (Submodule.comapSubtypeEquivOfLe (p := L ⊓ In k) (q := L) inf_le_left).symm
    exact Module.Projective.of_equiv eq
  have hmono : Monotone N := fun a b h => Submodule.comap_mono (inf_le_inf_left _ (In_mono h))
  refine hasProjectiveDimensionLE_one_of_wellOrderedChain N hmono ?_ hNproj fun j => ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨n, hn⟩ := hL x x.property
    exact Submodule.mem_iSup_of_mem n ⟨x.property, hn⟩
  · cases j with
    | zero =>
      have h : (⨆ i < 0, N i) = ⊥ := by simp
      rw [h]
      exact Module.Projective.of_basis (Module.Basis.empty (ι := Empty) (R := R_222) _)
    | succ j =>
      have h : (⨆ i < j + 1, N i) = N j :=
        le_antisymm (iSup₂_le fun i hi => hmono (Nat.lt_succ_iff.mp hi))
          (le_iSup₂_of_le j (Nat.lt_succ_self j) le_rfl)
      rw [h]
      exact hNproj j

/-! ### Left ideals not inside `I` are finitely generated -/

/-- The elements whose columns `≥ m` vanish form a finite-dimensional `ℚ`-subspace. -/
noncomputable def Cols (m : ℕ) : Submodule ℚ R_222 where
  carrier := {y | ∀ i j, m ≤ j → e y i j = 0}
  add_mem' hx hy i j hj := by rw [e_add, hx i j hj, hy i j hj, add_zero]
  zero_mem' i j _ := e_zero i j
  smul_mem' q y hy i j hj := by rw [e_smul, hy i j hj, mul_zero]

instance (m : ℕ) : FiniteDimensional ℚ (Cols m) := by
  let f : Cols m →ₗ[ℚ] (Fin m × Fin m → ℚ) :=
    { toFun := fun y p => e y p.1 p.2
      map_add' := fun x y => funext fun p => e_add _ _ _ _
      map_smul' := fun q x => funext fun p => e_smul _ _ _ _ }
  refine Module.Finite.of_injective f fun x y h => Subtype.ext (ext222 fun i j => ?_)
  by_cases hj : j < m
  · by_cases hi : i ≤ j
    · exact congrFun h (⟨i, by omega⟩, ⟨j, hj⟩)
    · rw [e_eq_zero_of_lt _ (by omega : j < i), e_eq_zero_of_lt _ (by omega : j < i)]
  · rw [x.property i j (not_lt.mp hj), y.property i j (not_lt.mp hj)]

/-- **A left ideal containing an element that is not eventually zero is finitely generated.** -/
theorem fg_of_not_le (L : Ideal R_222) {x : R_222} (hx : x ∈ L) (hxI : ¬ ∃ n, RowsFrom n x) :
    L.FG := by
  classical
  obtain ⟨c, m, hm⟩ := exists_scalar x
  have hc : c ≠ 0 := by
    rintro rfl
    exact hxI ⟨m, fun i hi j => by rw [hm i hi j]; simp⟩
  -- `x' = c⁻¹ x` is the identity on rows `≥ m`
  set x' := algebraMap ℚ R_222 c⁻¹ * x with hx'
  have hx'L : x' ∈ L := L.mul_mem_left _ hx
  have hx'm : ∀ i, m ≤ i → ∀ j, e x' i j = if i = j then 1 else 0 := by
    intro i hi j
    rw [hx', ← Algebra.smul_def, e_smul, hm i hi j]
    split_ifs <;> simp [hc]
  -- every `y` with columns `< m` zero lies in `L`
  have hcolL : ∀ y : R_222, (∀ i j, j < m → e y i j = 0) → y ∈ L := by
    intro y hy
    have : y * x' = y := by
      refine ext222 fun a j => ?_
      rw [e_mul]
      by_cases hmj : m ≤ j
      · rw [Finset.sum_eq_single j]
        · rw [hx'm j hmj j, ite_eq_left rfl, mul_one]
        · intro k hk hkj
          by_cases hkm : k < m
          · rw [hy a k hkm, zero_mul]
          · rw [hx'm k (not_lt.mp hkm) j, ite_eq_right hkj, mul_zero]
        · intro h
          exact absurd (Finset.self_mem_range_succ j) h
      · rw [hy a j (not_le.mp hmj)]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hy a k (by omega), zero_mul]
    rw [← this]
    exact L.mul_mem_left _ hx'L
  -- the idempotent `f = 1 - ∑_{i<m} E_{ii}`
  set f : R_222 := 1 - ∑ i ∈ Finset.range m, E i i with hf
  have hfe : ∀ a j, e f a j = if a = j ∧ m ≤ a then 1 else 0 := by
    intro a j
    rw [hf, e_sub, e_one, e_sum]
    simp only [e_E']
    by_cases haj : a = j
    · subst haj
      by_cases ham : m ≤ a
      · rw [Finset.sum_eq_zero fun i hi => ite_eq_right (fun h => by
          rw [Finset.mem_range] at hi; have := h.2.1; omega)]
        simp [ham]
      · rw [Finset.sum_eq_single a]
        · simp [ham]
        · intro b _ hb; exact ite_eq_right (fun h => hb h.2.1.symm)
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => haj (h.2.1.trans h.2.2.symm))]
      simp [haj]
  have hfL : f ∈ L := hcolL f fun i j hj => by
    rw [hfe, ite_eq_right (fun h => by have := h.1; have := h.2; omega)]
  -- `L ∩ Cols m` is finite dimensional
  obtain ⟨t, ht⟩ : (L.restrictScalars ℚ ⊓ Cols m).FG :=
    Submodule.FG.of_le_of_isNoetherian (T := Cols m) inf_le_right
  refine ⟨insert f t, le_antisymm ?_ (fun z hz => ?_)⟩
  · refine Ideal.span_le.mpr fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hfL
    · have : z ∈ L.restrictScalars ℚ ⊓ Cols m := by
        rw [← ht]; exact Submodule.subset_span hz
      exact this.1
  · -- `z = z f + z (1 - f)`
    have hzf : z * f ∈ Submodule.span R_222 (↑(insert f t)) :=
      Submodule.smul_mem _ z (Submodule.subset_span (Finset.mem_insert_self f t))
    have hrest : z - z * f ∈ L.restrictScalars ℚ ⊓ Cols m := by
      refine ⟨?_, fun i j hj => ?_⟩
      · have hzfL : z * f ∈ L := hcolL _ fun i j hj => by
          rw [e_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hfe, ite_eq_right (fun h => by omega), mul_zero]
        exact L.sub_mem hz hzfL
      · rw [e_sub, e_mul, Finset.sum_eq_single j]
        · rw [hfe, ite_eq_left ⟨rfl, hj⟩, mul_one, sub_self]
        · intro k _ hk
          rw [hfe, ite_eq_right (fun h => hk h.1), mul_zero]
        · intro h; exact absurd (Finset.self_mem_range_succ j) h
    rw [← ht] at hrest
    have h2 : z - z * f ∈ Submodule.span R_222 (↑(insert f t)) :=
      Submodule.span_le_restrictScalars ℚ R_222 _
        (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert f t)) hrest)
    have := Submodule.add_mem _ h2 hzf
    rwa [sub_add_cancel] at this

/-! ### The global dimension -/

theorem rowsFrom_iff_mem_Iid (x : R_222) : (∃ n, RowsFrom n x) ↔ x ∈ R_222.P70L.Iid := by
  rw [R_222.P70L.mem_Iid]
  refine exists_congr fun n => ⟨fun h i hi v => ?_, fun h i hi j => ?_⟩
  · exact apply_eq_zero_of_forall _ v i fun j _ => h i hi j
  · exact h i hi _

/-- **Every left ideal of `R_222` has projective dimension `≤ 1`.** -/
theorem hasPDLE_one_ideal (L : Ideal R_222) : HasProjectiveDimensionLE (ModuleCat.of R_222 L) 1 := by
  by_cases hL : ∀ x ∈ L, ∃ n, RowsFrom n x
  · exact hasPDLE_one_of_le L hL
  · push Not at hL
    obtain ⟨x, hx, hxI⟩ := hL
    have hfg := fg_of_not_le L hx (by push Not; exact hxI)
    have := R_222.P71L.semihereditary_left L hfg
    exact hasProjectiveDimensionLE_one_of_projective L

/-- **The left global dimension of `R_222` is `2`.** -/
theorem globalDimension_eq_two : globalDimension.{0} R_222 = 2 :=
  DartLean.globalDimension_eq_two R_222 hasPDLE_one_ideal R_222.P70L.not_projective_Iid

end R_222.GD

end DartLean
