module

public import DartLean.Slop.Rings.R_174.Pairing
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.DFinsupp
public import DartLean.Slop.Rings.R_174.Splitting
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

public section

/-! # Assembly of finite diagonal blocks in the row-and-column-finite ring -/

namespace DartLean.R_174

open EndFinsupp
open scoped Matrix

section

variable {ι : Type*} (label : ℕ → ι)

/-- The coordinates in a single block. -/
abbrev BlockFiber (b : ι) := {j : ℕ // label j = b}

private noncomputable def blocksRepr :
    VV ≃ₗ[ℚ] Π₀ b, BlockFiber label b →₀ ℚ := by
  classical
  exact (Finsupp.domLCongr (Equiv.sigmaFiberEquiv label).symm).trans
    (sigmaFinsuppLequivDFinsupp ℚ)

private theorem blocksRepr_apply (x : VV) (b : ι) (i : BlockFiber label b) :
    blocksRepr label x b i = x i := by
  simp [blocksRepr, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.split_apply, Finsupp.equivMapDomain_apply, Equiv.sigmaFiberEquiv]

variable [∀ b, Fintype (BlockFiber label b)]

private noncomputable def blockEnd
    (M : ∀ b, Matrix (BlockFiber label b) (BlockFiber label b) ℚ) : Module.End ℚ VV :=
  (blocksRepr label).symm.toLinearMap.comp
    ((DFinsupp.mapRange.linearMap fun b =>
      let e := Finsupp.linearEquivFunOnFinite ℚ ℚ (BlockFiber label b)
      e.symm.toLinearMap.comp ((M b).mulVecLin.comp e.toLinearMap)).comp
        (blocksRepr label).toLinearMap)

private theorem blockEnd_apply (M : ∀ b, Matrix (BlockFiber label b) (BlockFiber label b) ℚ)
    (x : VV) (b : ι) (i : BlockFiber label b) :
    blockEnd label M x i = ((M b) *ᵥ fun j : BlockFiber label b => x j) i := by
  rw [← blocksRepr_apply label (blockEnd label M x) b i]
  change (blocksRepr label) ((blocksRepr label).symm _) b i = _
  simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, DFinsupp.mapRange.linearMap_apply,
    LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
  rfl

variable [DecidableEq ι]

private theorem entry_blockEnd (M : ∀ b, Matrix (BlockFiber label b) (BlockFiber label b) ℚ)
    (i j : ℕ) :
    entry (blockEnd label M) i j =
      if h : label j = label i then M (label i) ⟨i, rfl⟩ ⟨j, h⟩ else 0 := by
  classical
  change blockEnd label M (Finsupp.single j 1) (⟨i, rfl⟩ : BlockFiber label (label i)).val = _
  rw [blockEnd_apply]
  split_ifs with h
  · have hfun : (fun k : BlockFiber label (label i) => Finsupp.single j (1 : ℚ) k) =
        Pi.single (⟨j, h⟩ : BlockFiber label (label i)) 1 := by
      funext k
      simp [Finsupp.single_apply, Pi.single_apply, Subtype.ext_iff, eq_comm]
    rw [hfun, Matrix.mulVec_single_one]
    rfl
  · have hfun : (fun k : BlockFiber label (label i) => Finsupp.single j (1 : ℚ) k) = 0 := by
      funext k
      apply Finsupp.single_eq_of_ne
      intro hk
      exact h (hk ▸ k.property)
    rw [hfun, Matrix.mulVec_zero]
    rfl

omit [DecidableEq ι] in
private theorem blockEnd_mem (M : ∀ b, Matrix (BlockFiber label b) (BlockFiber label b) ℚ) :
    blockEnd label M ∈ R_174Sub := by
  classical
  intro i
  have hfinite : (Set.range (Subtype.val : BlockFiber label (label i) → ℕ)).Finite :=
    Set.finite_range _
  refine hfinite.subset fun j hj => ?_
  change entry (blockEnd label M) i j ≠ 0 at hj
  rw [entry_blockEnd] at hj
  split at hj
  · exact ⟨⟨j, ‹label j = label i›⟩, rfl⟩
  · exact False.elim (hj rfl)

/-- A product of finite matrix rings acts blockwise on the coordinate space. -/
noncomputable def assembleBlocks :
    (∀ b, Matrix (BlockFiber label b) (BlockFiber label b) ℚ) →+* R_174 where
  toFun M := ⟨blockEnd label M, blockEnd_mem label M⟩
  map_zero' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Finsupp.ext
    intro i
    change blockEnd label 0 x (⟨i, rfl⟩ : BlockFiber label (label i)).val = 0
    rw [blockEnd_apply]
    simp
  map_add' M N := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Finsupp.ext
    intro i
    change blockEnd label (M + N) x (⟨i, rfl⟩ : BlockFiber label (label i)).val =
      blockEnd label M x (⟨i, rfl⟩ : BlockFiber label (label i)).val +
        blockEnd label N x (⟨i, rfl⟩ : BlockFiber label (label i)).val
    rw [blockEnd_apply, blockEnd_apply, blockEnd_apply, Pi.add_apply, Matrix.add_mulVec]
    rfl
  map_one' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Finsupp.ext
    intro i
    change blockEnd label 1 x (⟨i, rfl⟩ : BlockFiber label (label i)).val = x i
    rw [blockEnd_apply, Pi.one_apply, Matrix.one_mulVec]
  map_mul' M N := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Finsupp.ext
    intro i
    change blockEnd label (M * N) x (⟨i, rfl⟩ : BlockFiber label (label i)).val =
      blockEnd label M (blockEnd label N x) (⟨i, rfl⟩ : BlockFiber label (label i)).val
    rw [blockEnd_apply, blockEnd_apply, Pi.mul_apply, ← Matrix.mulVec_mulVec]
    congr 2
    funext j
    exact (blockEnd_apply label N x (label i) j).symm

theorem entry_assembleBlocks (M : ∀ b, Matrix (BlockFiber label b) (BlockFiber label b) ℚ)
    (i j : ℕ) : entry ((assembleBlocks label M).toEnd) i j =
      if h : label j = label i then M (label i) ⟨i, rfl⟩ ⟨j, h⟩ else 0 :=
  entry_blockEnd label M i j

end

end DartLean.R_174

end

public section

/-! # Finite blocks for sums of two units in the row-and-column-finite ring -/

namespace DartLean.R_174

/-- Simultaneously avoid zero and the spectra of two rational matrices. The matrices can have
different sizes. -/
theorem exists_scalar_sub_units {i j : Type*} [Fintype i] [DecidableEq i]
    [Fintype j] [DecidableEq j] (A : Matrix i i ℚ) (B : Matrix j j ℚ) :
    ∃ q : ℚ, q ≠ 0 ∧ IsUnit (A - Matrix.scalar i q) ∧ IsUnit (B - Matrix.scalar j q) := by
  classical
  let p := Polynomial.X * A.charpoly * B.charpoly
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero A.charpoly_monic.ne_zero)
    B.charpoly_monic.ne_zero
  obtain ⟨q, hq⟩ := (p.roots.toFinset.finite_toSet).exists_notMem
  have he : p.eval q ≠ 0 := by
    intro hz
    exact hq (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz))
  have hn : q * A.charpoly.eval q * B.charpoly.eval q ≠ 0 := by
    simpa [p] using he
  simp only [ne_eq, mul_eq_zero, not_or] at hn
  refine ⟨q, hn.1.1, ?_, ?_⟩
  · rw [← neg_sub (Matrix.scalar _ q), IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det, ← A.eval_charpoly]
    exact isUnit_iff_ne_zero.mpr hn.1.2
  · rw [← neg_sub (Matrix.scalar _ q), IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det, ← B.eval_charpoly]
    exact isUnit_iff_ne_zero.mpr hn.2

/-- When the previous block is fixed, choose the next scalar so the next diagonal
and the two-interval block are invertible when the off-diagonal entries go with
the summand having diagonal `D - q I`. -/
theorem exists_scalar_sub_paired_unit {i j : Type*} [Fintype i] [DecidableEq i]
    [Fintype j] [DecidableEq j] (P : Matrix i i ℚ) [Invertible P]
    (B : Matrix i j ℚ) (C : Matrix j i ℚ) (D : Matrix j j ℚ) :
    ∃ q : ℚ, q ≠ 0 ∧ IsUnit (D - Matrix.scalar j q) ∧
      IsUnit (Matrix.fromBlocks P B C (D - Matrix.scalar j q)) := by
  obtain ⟨q, hq, hd, hs⟩ := exists_scalar_sub_units D (D - C * ⅟P * B)
  refine ⟨q, hq, hd, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁.mpr ?_⟩
  convert hs using 1
  abel

/-- The paired block is invertible when the off-diagonal entries go with the summand
having scalar diagonal. The other summand's next diagonal is invertible as well. -/
theorem exists_scalar_paired_unit {i j : Type*} [Fintype i] [DecidableEq i]
    [Fintype j] [DecidableEq j] (P : Matrix i i ℚ) [Invertible P]
    (B : Matrix i j ℚ) (C : Matrix j i ℚ) (D : Matrix j j ℚ) :
    ∃ q : ℚ, q ≠ 0 ∧ IsUnit (D - Matrix.scalar j q) ∧
      IsUnit (Matrix.fromBlocks P B C (Matrix.scalar j q)) := by
  obtain ⟨q, hq, hd, hs⟩ := exists_scalar_sub_units D (C * ⅟P * B)
  refine ⟨q, hq, hd, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁.mpr ?_⟩
  rw [← IsUnit.neg_iff, neg_sub]
  exact hs

/-- A coordinate cutoff can be enlarged to bound both the forward image of its head
and the backward influence on that head. -/
theorem exists_block_cutoff (A : R_174) (k : ℕ) :
    ∃ l > k, (∀ x ∈ head k, A.toEnd x ∈ head l) ∧
      (∀ x ∈ tail l, A.toEnd x ∈ tail k) := by
  obtain ⟨m, hm⟩ := exists_le_head ((head_fg k).map A.toEnd)
  obtain ⟨n, hn⟩ := exists_tail_map A.property k
  refine ⟨max (k + 1) (max m n), (Nat.lt_succ_self k).trans_le (le_max_left ..), ?_, ?_⟩
  · exact fun x hx => head_mono ((le_max_left m n).trans (le_max_right ..)) (hm ⟨x, hx, rfl⟩)
  · exact fun x hx => hn x (tail_anti ((le_max_right m n).trans (le_max_right ..)) hx)


open EndFinsupp

private noncomputable def cutoff (A : R_174) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (exists_block_cutoff A (cutoff A n)).choose

private theorem cutoff_spec (A : R_174) (n : ℕ) :
    cutoff A n < cutoff A (n + 1) ∧
      (∀ x ∈ head (cutoff A n), A.toEnd x ∈ head (cutoff A (n + 1))) ∧
      (∀ x ∈ tail (cutoff A (n + 1)), A.toEnd x ∈ tail (cutoff A n)) :=
  (exists_block_cutoff A (cutoff A n)).choose_spec

private theorem cutoff_strictMono (A : R_174) : StrictMono (cutoff A) :=
  strictMono_nat_of_lt_succ fun n => (cutoff_spec A n).1

private theorem cutoff_ge (A : R_174) (n : ℕ) : n ≤ cutoff A n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact ih.trans_lt (cutoff_spec A n).1

private theorem exists_cutoff (A : R_174) (i : ℕ) : ∃ n, i < cutoff A (n + 1) :=
  ⟨i, (Nat.lt_succ_self i).trans_le (cutoff_ge A (i + 1))⟩

private noncomputable def interval (A : R_174) (i : ℕ) : ℕ :=
  Nat.find (exists_cutoff A i)

private theorem interval_spec (A : R_174) (i : ℕ) :
    cutoff A (interval A i) ≤ i ∧ i < cutoff A (interval A i + 1) := by
  refine ⟨?_, Nat.find_spec (exists_cutoff A i)⟩
  have hmin := @Nat.find_min (fun n => i < cutoff A (n + 1)) _ (exists_cutoff A i)
  cases h : interval A i with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hn : n < Nat.find (exists_cutoff A i) := by
      change n < interval A i
      omega
    exact Nat.le_of_not_gt (hmin hn)

private theorem entry_eq_zero_of_interval_gap (A : R_174) (i j : ℕ)
    (h : interval A i + 1 < interval A j ∨ interval A j + 1 < interval A i) :
    entry A.toEnd i j = 0 := by
  have hi := interval_spec A i
  have hj := interval_spec A j
  rcases h with h | h
  · have hj' : cutoff A (interval A i + 2) ≤ j :=
      ((cutoff_strictMono A).monotone (by omega)).trans hj.1
    have htail : Finsupp.single j (1 : ℚ) ∈ tail (cutoff A (interval A i + 2)) :=
      mem_tail.mpr fun l hl => Finsupp.single_eq_of_ne (by omega)
    exact mem_tail.mp ((cutoff_spec A (interval A i + 1)).2.2 _ htail) i hi.2
  · have hi' : cutoff A (interval A j + 2) ≤ i :=
      ((cutoff_strictMono A).monotone (by omega)).trans hi.1
    have hhead : Finsupp.single j (1 : ℚ) ∈ head (cutoff A (interval A j + 1)) :=
      mem_head.mpr fun l hl => Finsupp.single_eq_of_ne (by omega)
    exact mem_head.mp ((cutoff_spec A (interval A j + 1)).2.1 _ hhead) i hi'

private theorem finite_interval_bounded (A : R_174) (m : ℕ) :
    {i : ℕ | interval A i ≤ m}.Finite := by
  refine (Set.finite_Iio (cutoff A (m + 1))).subset fun i hi => ?_
  exact (interval_spec A i).2.trans_le ((cutoff_strictMono A).monotone (Nat.succ_le_succ hi))

private noncomputable instance intervalFintype (A : R_174) (n : ℕ) :
    Fintype (BlockFiber (interval A) n) :=
  ((finite_interval_bounded A n).subset (t := {i | interval A i = n})
    (fun _ h => Nat.le_of_eq h)).fintype

private noncomputable def pairLabel (A : R_174) (shift : Bool) (i : ℕ) : ℕ :=
  (interval A i + if shift then 1 else 0) / 2

private noncomputable instance pairLabelFintype (A : R_174) (shift : Bool) (b : ℕ) :
    Fintype (BlockFiber (pairLabel A shift) b) :=
  ((finite_interval_bounded A (2 * b + 1)).subset (t := {i | pairLabel A shift i = b}) (by
    intro i hi
    change interval A i ≤ 2 * b + 1
    change (interval A i + if shift then 1 else 0) / 2 = b at hi
    cases shift <;> simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at hi <;> omega)).fintype

private noncomputable def rect (A : R_174) (n m : ℕ) :
    Matrix (BlockFiber (interval A) n) (BlockFiber (interval A) m) ℚ :=
  fun i j => entry A.toEnd i j

private noncomputable def diag (A : R_174) (shift : Bool) (n : ℕ) (q : ℚ) :
    Matrix (BlockFiber (interval A) n) (BlockFiber (interval A) n) ℚ :=
  if shift then rect A n n - Matrix.scalar _ q else Matrix.scalar _ q

private noncomputable def pairedMatrix (A : R_174) (shift : Bool) (n : ℕ) (p q : ℚ) :
    Matrix (BlockFiber (interval A) n ⊕ BlockFiber (interval A) (n + 1))
      (BlockFiber (interval A) n ⊕ BlockFiber (interval A) (n + 1)) ℚ :=
  Matrix.fromBlocks (diag A shift n p) (rect A n (n + 1)) (rect A (n + 1) n)
    (diag A shift (n + 1) q)

private theorem diag_false_isUnit (A : R_174) (n : ℕ) {q : ℚ} (hq : q ≠ 0) :
    IsUnit (diag A false n q) :=
  (isUnit_iff_ne_zero.mpr hq).map (Matrix.scalar _)

private theorem choose_next_scalar (A : R_174) (n : ℕ) (p : ℚ)
    (hp : p ≠ 0) (hdiag : IsUnit (diag A true n p)) :
    ∃ q, q ≠ 0 ∧ IsUnit (diag A true (n + 1) q) ∧
      IsUnit (pairedMatrix A (n % 2 == 1) n p q) := by
  by_cases h : n % 2 = 1
  · let _ := hdiag.invertible
    simpa only [pairedMatrix, h, beq_self_eq_true, diag, ite_true] using
      exists_scalar_sub_paired_unit (diag A true n p) (rect A n (n + 1)) (rect A (n + 1) n)
        (rect A (n + 1) (n + 1))
  · let _ := (diag_false_isUnit A n hp).invertible
    have hb : (n % 2 == 1) = false := by simpa using h
    simpa only [pairedMatrix, hb, diag, ite_true, Bool.false_eq_true, ite_false] using
      exists_scalar_paired_unit (diag A false n p) (rect A n (n + 1)) (rect A (n + 1) n)
        (rect A (n + 1) (n + 1))

private noncomputable def scalars (A : R_174) :
    ∀ n, {q : ℚ // q ≠ 0 ∧ IsUnit (diag A true n q)}
  | 0 =>
    let h := exists_scalar_sub_units (rect A 0 0) (rect A 0 0)
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  | n + 1 =>
    let p := scalars A n
    let h := choose_next_scalar A n p p.property.1 p.property.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩

private theorem scalars_paired (A : R_174) (n : ℕ) :
    IsUnit (pairedMatrix A (n % 2 == 1) n (scalars A n) (scalars A (n + 1))) :=
  (choose_next_scalar A n (scalars A n) (scalars A n).property.1
    (scalars A n).property.2).choose_spec.2.2


private theorem pairLabel_false_spec (A : R_174) (b i : ℕ) :
    pairLabel A false i = b ↔ interval A i = 2 * b ∨ interval A i = 2 * b + 1 := by
  change (interval A i + 0) / 2 = b ↔ _
  omega

private theorem pairLabel_true_spec (A : R_174) (b i : ℕ) :
    pairLabel A true i = b + 1 ↔ interval A i = 2 * b + 1 ∨ interval A i = 2 * b + 2 := by
  change (interval A i + 1) / 2 = b + 1 ↔ _
  omega

private theorem pairLabel_true_zero (A : R_174) (i : ℕ) :
    pairLabel A true i = 0 ↔ interval A i = 0 := by
  change (interval A i + 1) / 2 = 0 ↔ _
  omega

private noncomputable def mergedFiber (A : R_174) (shift : Bool) (b n : ℕ)
    (h : ∀ i, pairLabel A shift i = b ↔ interval A i = n ∨ interval A i = n + 1) :
    BlockFiber (interval A) n ⊕ BlockFiber (interval A) (n + 1) ≃
      BlockFiber (pairLabel A shift) b :=
  Equiv.ofBijective (Sum.elim
    (fun i => ⟨i, (h i).mpr (Or.inl i.property)⟩)
    (fun i => ⟨i, (h i).mpr (Or.inr i.property)⟩)) (by
    constructor
    · intro i j hij
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun k : BlockFiber (pairLabel A shift) b => (k : ℕ)) hij))
      · have he : (i : ℕ) = (j : ℕ) := congrArg (fun k : BlockFiber (pairLabel A shift) b => (k : ℕ)) hij
        have hi := i.property
        have hj := j.property
        rw [he] at hi
        omega
      · have he : (i : ℕ) = (j : ℕ) := congrArg (fun k : BlockFiber (pairLabel A shift) b => (k : ℕ)) hij
        have hi := i.property
        have hj := j.property
        rw [he] at hi
        omega
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun k : BlockFiber (pairLabel A shift) b => (k : ℕ)) hij))
    · intro i
      rcases (h i).mp i.property with hn | hn
      · exact ⟨Sum.inl ⟨i, hn⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, hn⟩, rfl⟩)

private noncomputable def groupEntry (A : R_174) (shift : Bool) (i j : ℕ) : ℚ :=
  if interval A i = interval A j then
    let scalar := if i = j then (scalars A (interval A i) : ℚ) else 0
    if shift then entry A.toEnd i j - scalar else scalar
  else entry A.toEnd i j

private noncomputable def groupMatrix (A : R_174) (shift : Bool) (b : ℕ) :
    Matrix (BlockFiber (pairLabel A shift) b) (BlockFiber (pairLabel A shift) b) ℚ :=
  fun i j => groupEntry A shift i j

private theorem groupMatrix_paired (A : R_174) (shift : Bool) (b n : ℕ)
    (h : ∀ i, pairLabel A shift i = b ↔ interval A i = n ∨ interval A i = n + 1)
    (hs : (n % 2 == 1) = shift) :
    IsUnit (groupMatrix A shift b) := by
  let e := mergedFiber A shift b n h
  have hu := scalars_paired A n
  rw [hs] at hu
  have he := hu.map (Matrix.reindexRingEquiv ℚ e).toRingHom
  convert he using 1
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change groupMatrix A shift b (e i) (e j) =
    pairedMatrix A shift n (scalars A n) (scalars A (n + 1)) (e.symm (e i)) (e.symm (e j))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · have hi := i.property
    have hj := j.property
    change groupEntry A shift i j = diag A shift n (scalars A n) i j
    have hscalar : (scalars A (interval A i) : ℚ) = (scalars A n : ℚ) :=
      congrArg (fun k => (scalars A k : ℚ)) hi
    cases shift <;> simp [groupEntry, hi, hj, hscalar, diag, rect,
      Matrix.scalar_apply, Matrix.diagonal_apply, Subtype.ext_iff]
  · have hi := i.property
    have hj := j.property
    change groupEntry A shift i j = rect A n (n + 1) i j
    simp [groupEntry, hi, hj, rect]
  · have hi := i.property
    have hj := j.property
    change groupEntry A shift i j = rect A (n + 1) n i j
    simp [groupEntry, hi, hj, rect]
  · have hi := i.property
    have hj := j.property
    change groupEntry A shift i j = diag A shift (n + 1) (scalars A (n + 1)) i j
    have hscalar : (scalars A (interval A i) : ℚ) = (scalars A (n + 1) : ℚ) :=
      congrArg (fun k => (scalars A k : ℚ)) hi
    cases shift <;> simp [groupEntry, hi, hj, hscalar, diag, rect,
      Matrix.scalar_apply, Matrix.diagonal_apply, Subtype.ext_iff]

private theorem groupMatrix_true_zero (A : R_174) : IsUnit (groupMatrix A true 0) := by
  let e : BlockFiber (interval A) 0 ≃ BlockFiber (pairLabel A true) 0 :=
    Equiv.subtypeEquivRight fun i => (pairLabel_true_zero A i).symm
  have hu := (scalars A 0).property.2.map (Matrix.reindexRingEquiv ℚ e).toRingHom
  convert hu using 1
  apply Matrix.ext
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change groupMatrix A true 0 (e i) (e j) =
    diag A true 0 (scalars A 0) (e.symm (e i)) (e.symm (e j))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  have hi := i.property
  have hj := j.property
  change groupEntry A true i j = diag A true 0 (scalars A 0) i j
  have hscalar : (scalars A (interval A i) : ℚ) = (scalars A 0 : ℚ) :=
    congrArg (fun k => (scalars A k : ℚ)) hi
  simp [groupEntry, hi, hj, hscalar, diag, rect, Matrix.scalar_apply, Matrix.diagonal_apply,
    Subtype.ext_iff]

private theorem groupMatrix_isUnit (A : R_174) (shift : Bool) (b : ℕ) :
    IsUnit (groupMatrix A shift b) := by
  cases shift with
  | false =>
    exact groupMatrix_paired A false b (2 * b) (pairLabel_false_spec A b) (by simp)
  | true =>
    cases b with
    | zero => exact groupMatrix_true_zero A
    | succ b =>
      exact groupMatrix_paired A true (b + 1) (2 * b + 1)
        (pairLabel_true_spec A b) (by simp [Nat.add_mod])

private theorem interval_gap_of_ne_labels (A : R_174) {i j : ℕ}
    (h₀ : pairLabel A false j ≠ pairLabel A false i)
    (h₁ : pairLabel A true j ≠ pairLabel A true i) :
    interval A i + 1 < interval A j ∨ interval A j + 1 < interval A i := by
  change interval A j / 2 ≠ interval A i / 2 at h₀
  change (interval A j + 1) / 2 ≠ (interval A i + 1) / 2 at h₁
  omega

/-- The rational row-and-column-finite ring is 2-good. Alternating boundaries of a block
tridiagonal matrix are assigned to two different summands, each with finite diagonal blocks. -/
theorem exists_sum_units (A : R_174) : ∃ U V : R_174, IsUnit U ∧ IsUnit V ∧ A = U + V := by
  let U := assembleBlocks (pairLabel A false) (groupMatrix A false)
  let V := assembleBlocks (pairLabel A true) (groupMatrix A true)
  have hu (shift : Bool) : IsUnit (groupMatrix A shift) := by
    choose z hz using groupMatrix_isUnit A shift
    refine ⟨⟨groupMatrix A shift, (fun b => ↑(z b)⁻¹), ?_, ?_⟩, rfl⟩
    · funext b
      change groupMatrix A shift b * Units.val ((z b)⁻¹) = 1
      rw [← hz b]
      exact (z b).val_inv
    · funext b
      change Units.val ((z b)⁻¹) * groupMatrix A shift b = 1
      rw [← hz b]
      exact (z b).inv_val
  refine ⟨U, V, (hu false).map _, (hu true).map _, ?_⟩
  apply R_174.toEnd_injective
  rw [map_add]
  apply ext_of_entry
  intro i j
  change entry A.toEnd i j = entry U.toEnd i j + entry V.toEnd i j
  dsimp only [U, V]
  rw [entry_assembleBlocks, entry_assembleBlocks]
  split_ifs with h₀ h₁ h₁
  · have hi : interval A i = interval A j := by
      change interval A j / 2 = interval A i / 2 at h₀
      change (interval A j + 1) / 2 = (interval A i + 1) / 2 at h₁
      omega
    simp only [groupMatrix, groupEntry, Subtype.coe_mk, hi, ite_true, Bool.false_eq_true, ite_false]
    abel
  · have hi : interval A i ≠ interval A j := fun hi => h₁ (by unfold pairLabel; rw [hi])
    simp [groupMatrix, groupEntry, hi]
  · have hi : interval A i ≠ interval A j := fun hi => h₀ (by unfold pairLabel; rw [hi])
    simp [groupMatrix, groupEntry, hi]
  · simpa using entry_eq_zero_of_interval_gap A i j (interval_gap_of_ne_labels A h₀ h₁)

end DartLean.R_174

end
