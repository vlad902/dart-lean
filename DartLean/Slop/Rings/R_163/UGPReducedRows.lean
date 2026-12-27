module

public import DartLean.Slop.Rings.R_163.UGPWordRows
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-! Minimize the degrees of generators by invertible row operations
and by changing their lifts in a row quotient. -/

namespace DartLean.R163UGP

variable {F I X E : Type*}

section Operations

variable [Ring F] [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- Replace one basis row by itself minus a combination of the other rows. -/
def rowTransvection (i : I) (d : I → F) (h : d i = 0) :
    (I → F) ≃ₗ[F] (I → F) where
  toFun x := x - x i • d
  invFun x := x + x i • d
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]
  left_inv x := by simp [h]
  right_inv x := by simp [h]

lemma linearMap_on_rows {M : Type*} [AddCommGroup M] [Module F M]
    (f : (I → F) →ₗ[F] M) (x : I → F) :
    f x = ∑ i, x i • f (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne hj]

end Operations

variable [Fintype I] [DecidableEq I] [Fintype X]

/-- Zero has weight zero. A row of degree `n` has weight `n+1`. -/
noncomputable def ambientRowWeight (v : X → WordAlgebra E) : ℕ :=
  Finset.univ.sup fun x => wordWeight (v x)

lemma ambientRowWeight_le_iff (v : X → WordAlgebra E) (n : ℕ) :
    ambientRowWeight v ≤ n ↔ ∀ x, wordWeight (v x) ≤ n := by
  simp [ambientRowWeight, Finset.sup_le_iff]

lemma ambientRow_bounded (v : X → WordAlgebra E) (x : X) :
    BoundedDegree (ambientRowWeight v - 1) (v x) := by
  apply (wordWeight_succ_bound (v x)).mono
  exact Nat.sub_le_sub_right ((ambientRowWeight_le_iff v _).mp le_rfl x) 1

lemma ambientRowWeight_le_of_part_zero (n : ℕ) (v : X → WordAlgebra E)
    (h : ∀ x, BoundedDegree n (v x)) (hz : rowPart n v = 0) :
    ambientRowWeight v ≤ n := by
  apply (ambientRowWeight_le_iff v _).mpr
  intro x
  exact (h x).lt_weight_of_part_zero (congrFun hz x)

/-- A least-weight system of lifts among all invertible changes of the tuple. -/
lemma exists_minimal_lifts (N : Submodule (WordAlgebra E) (X → WordAlgebra E))
    (f : (I → WordAlgebra E) →ₗ[WordAlgebra E] ((X → WordAlgebra E) ⧸ N)) :
    ∃ (e : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E))
      (v : I → X → WordAlgebra E),
      (∀ i, N.mkQ (v i) = f (e (Pi.single i 1))) ∧
      ∀ i (d : I → WordAlgebra E) (r : X → WordAlgebra E), d i = 0 →
        r ∈ N →
        ambientRowWeight (v i - ∑ j, d j • v j - r) ≥ ambientRowWeight (v i) := by
  classical
  let Candidate := fun (n : ℕ) => ∃
      (e : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E))
      (v : I → X → WordAlgebra E),
      (∀ i, N.mkQ (v i) = f (e (Pi.single i 1))) ∧
      (∑ j, ambientRowWeight (v j)) = n
  have hEx : ∃ n, Candidate n := by
    choose w hw using fun i : I => N.mkQ_surjective (f (Pi.single i 1))
    exact ⟨_, LinearEquiv.refl _ _, w, hw, rfl⟩
  obtain ⟨e, v, hv, hmin⟩ := Nat.find_spec hEx
  refine ⟨e, v, hv, ?_⟩
  intro i d r hd hr
  by_contra! hcontra
  let t := rowTransvection i d hd
  let s := v i - ∑ j, d j • v j - r
  let v' (j : I) := if j = i then s else v j
  have hqr : N.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hr
  have hv' (j : I) : N.mkQ (v' j) = f ((t.trans e) (Pi.single j 1)) := by
    have hm : f (e d) = ∑ j, d j • N.mkQ (v j) := by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv] using
        linearMap_on_rows (f.comp e.toLinearMap) d
    change N.mkQ (v' j) = f (e (Pi.single j 1 - (Pi.single j 1 : I → WordAlgebra E) i • d))
    by_cases hj : j = i
    · subst j
      simp only [v', s, ite_eq_left rfl, map_sub, map_sum, map_smul, hqr, sub_zero,
        Pi.single_eq_same, one_smul, hv]
      rw [hm]
      simp only [hv]
    · simp [v', hj, hv]
  have hstrict : (∑ j, ambientRowWeight (v' j)) < ∑ j, ambientRowWeight (v j) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : j = i
      · subst j
        simpa [v', s] using hcontra.le
      · simp [v', hj]
    · simpa [v', s] using hcontra
  have hn := Nat.find_min' hEx (show Candidate (∑ j, ambientRowWeight (v' j)) from
    ⟨t.trans e, v', hv', rfl⟩)
  omega

end DartLean.R163UGP

end

@[expose] public section

/-! Constant rows and coefficient augmentation. -/

namespace DartLean.R163UGP

variable {E X I : Type*}

/-- The vector of constant coefficients of a row. -/
noncomputable def rowAugmentation : (X → WordAlgebra E) →ₗ[ZMod 2] (X → ZMod 2) :=
  LinearMap.pi fun i => ((FunLike.evalLinearMap (ZMod 2) (FreeMonoid E →₀ ZMod 2) 1).comp
    (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap).comp (LinearMap.proj i)

@[simp] lemma rowAugmentation_apply (v : X → WordAlgebra E) (i : X) :
    rowAugmentation v i = (v i).coeff 1 := rfl

lemma rowAugmentation_smul (a : WordAlgebra E) (v : X → WordAlgebra E) :
    rowAugmentation (a • v) = wordAugmentation a • rowAugmentation v := by
  funext i
  exact wordAugmentation.map_mul a (v i)

/-- Embed scalar rows as constant rows over the word algebra. -/
noncomputable def embedConstantRow : (X → ZMod 2) →ₗ[ZMod 2] (X → WordAlgebra E) :=
  LinearMap.pi fun i => (MonoidAlgebra.lsingle 1).comp (LinearMap.proj i)

@[simp] lemma embedConstantRow_apply (v : X → ZMod 2) (i : X) :
    embedConstantRow (E := E) v i = MonoidAlgebra.single 1 (v i) := rfl

lemma rowAugmentation_embedConstantRow (v : X → ZMod 2) :
    rowAugmentation (embedConstantRow (E := E) v) = v := by
  funext i
  exact wordAugmentation_single_one (v i)

lemma embedConstantRow_rowAugmentation_of_homogeneous (v : X → WordAlgebra E)
    (hv : ∀ i, Homogeneous 0 (v i)) :
    embedConstantRow (rowAugmentation v) = v := by
  funext i
  exact (homogeneousPart_zero (v i)).symm.trans (hv i).part_eq

lemma rowAugmentation_eq_zero_of_mem_span {K : Set (X → WordAlgebra E)}
    (hK : ∀ a ∈ K, ∀ i, Homogeneous 1 (a i)) (v : X → WordAlgebra E)
    (hv : v ∈ Submodule.span (WordAlgebra E) K) : rowAugmentation v = 0 := by
  induction hv using Submodule.span_induction with
  | mem a ha =>
    funext i
    change (a i).coeff 1 = 0
    by_contra hn
    exact Nat.zero_ne_one (hK a ha i 1 (Finsupp.mem_support_iff.mpr hn))
  | zero => exact map_zero rowAugmentation
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [rowAugmentation_smul, ha, smul_zero]

/-- An invertible row change induces an invertible scalar row change on
constant coefficients. -/
lemma rowAugmentation_linearEquiv [Finite I]
    (e : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E)) :
    ∃ e0 : (I → ZMod 2) ≃ₗ[ZMod 2] (I → ZMod 2),
      ∀ v, rowAugmentation (e v) = e0 (rowAugmentation v) := by
  classical
  let _ := Fintype.ofFinite I
  let lift (f : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E)) :
      (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    rowAugmentation.comp ((f.toLinearMap.restrictScalars (ZMod 2)).comp embedConstantRow)
  have h (f : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E))
      (v : I → WordAlgebra E) : rowAugmentation (f v) = lift f (rowAugmentation v) := by
    have hsum (w : I → WordAlgebra E) :
        rowAugmentation (f w) =
          ∑ i, (w i).coeff 1 • rowAugmentation (f (Pi.single i 1)) := by
      rw [show f w = f.toLinearMap w from rfl, linearMap_on_rows f.toLinearMap w, map_sum]
      simp only [rowAugmentation_smul, wordAugmentation_apply]
      rfl
    change rowAugmentation (f v) = rowAugmentation (f (embedConstantRow (rowAugmentation v)))
    rw [hsum, hsum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hcomp (f : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E)) :
      (lift f).comp (lift f.symm) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change lift f (rowAugmentation (f.symm (embedConstantRow v))) = v
    rw [← h f, LinearEquiv.apply_symm_apply, rowAugmentation_embedConstantRow]
  refine ⟨LinearEquiv.ofLinearMap (lift e) (lift e.symm) (hcomp e)
    (by simpa only [LinearEquiv.symm_symm] using hcomp e.symm), h e⟩

end DartLean.R163UGP

end

@[expose] public section

/-! Coordinate supports and scalar changes on their free spans. -/

namespace DartLean.R163UGP

variable {R I X E : Type*} [Ring R]

/-- Extend a row by zero outside a selected set of coordinates. -/
noncomputable def extendSupportedRow (p : I → Prop) :
    ({i // p i} →₀ R) →ₗ[R] (I → R) :=
  open Classical in LinearMap.pi fun i => if h : p i then
    FunLike.evalLinearMap R ({i // p i} →₀ R) ⟨i, h⟩ else 0

lemma extendSupportedRow_apply_of_pos (p : I → Prop) (x : {i // p i} →₀ R) (i : I) (h : p i) :
    extendSupportedRow p x i = x ⟨i, h⟩ := by
  classical
  simp [extendSupportedRow, h]

lemma extendSupportedRow_apply_of_neg (p : I → Prop) (x : {i // p i} →₀ R) (i : I) (h : ¬ p i) :
    extendSupportedRow p x i = 0 := by
  classical
  simp [extendSupportedRow, h]

lemma extendSupportedRow_single [DecidableEq I] (p : I → Prop) (i : {j // p j}) (a : R) :
    extendSupportedRow p (Finsupp.single i a) = Pi.single i.val a := by
  classical
  funext j
  by_cases hj : p j
  · rw [extendSupportedRow_apply_of_pos _ _ _ hj]
    by_cases he : j = i.val
    · subst j
      simp
    · simp [Pi.single_eq_of_ne he, show i ≠ ⟨j, hj⟩ from fun hh =>
        he (congrArg Subtype.val hh).symm]
  · have hn : j ≠ i.val := fun hh => hj (hh.symm ▸ i.property)
    rw [extendSupportedRow_apply_of_neg _ _ _ hj, Pi.single_eq_of_ne hn]

lemma extendSupportedRow_injective (p : I → Prop) :
    Function.Injective (extendSupportedRow (R := R) p) := by
  intro a b h
  ext i
  simpa only [extendSupportedRow_apply_of_pos _ _ _ i.property] using congrFun h i.val

lemma mem_range_extendSupportedRow [Finite I] (p : I → Prop) (v : I → R) :
    v ∈ LinearMap.range (extendSupportedRow p) ↔ ∀ i, ¬ p i → v i = 0 := by
  classical
  let _ := Fintype.ofFinite {i // p i}
  constructor
  · rintro ⟨a, rfl⟩ i hi
    exact extendSupportedRow_apply_of_neg _ _ _ hi
  · intro h
    let e : ({i // p i} →₀ R) ≃ₗ[R] ({i // p i} → R) := Finsupp.linearEquivFunOnFinite R R _
    refine ⟨e.symm (fun i => v i.val), ?_⟩
    funext i
    by_cases hi : p i
    · rw [extendSupportedRow_apply_of_pos _ _ _ hi]
      simpa only [e, Finsupp.linearEquivFunOnFinite_apply] using congrFun (e.apply_symm_apply (fun j : {i // p i} => v j.val)) ⟨i, hi⟩
    · rw [extendSupportedRow_apply_of_neg _ _ _ hi, h i hi]

/-- The coordinate support and its complementary support split the row space. -/
lemma extendSupportedRow_isCompl [Finite I] (p : I → Prop) :
    IsCompl (LinearMap.range (extendSupportedRow (R := R) p))
      (LinearMap.range (extendSupportedRow (R := R) (fun i => ¬ p i))) := by
  classical
  apply isCompl_iff.mpr
  constructor
  · apply Submodule.disjoint_def.mpr
    intro v hv hw
    funext i
    by_cases hi : p i
    · exact (mem_range_extendSupportedRow _ _).mp hw i (not_not.mpr hi)
    · exact (mem_range_extendSupportedRow _ _).mp hv i hi
  · rw [codisjoint_iff]
    apply top_unique
    intro v _
    let a : I → R := fun i => if p i then v i else 0
    let b : I → R := fun i => if p i then 0 else v i
    refine Submodule.mem_sup.mpr ⟨a, ?_, b, ?_, ?_⟩
    · exact (mem_range_extendSupportedRow _ _).mpr fun i h => by simp [a, h]
    · exact (mem_range_extendSupportedRow _ _).mpr fun i h => by simp [b, not_not.mp h]
    · funext i
      by_cases hi : p i <;> simp [a, b, hi]

omit [Ring R] in
lemma linearCombination_constantFinsupp {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [Module (WordAlgebra E) M] [IsScalarTower (ZMod 2) (WordAlgebra E) M]
    (v : I → M) (a : I →₀ ZMod 2) :
    Finsupp.linearCombination (WordAlgebra E) v (constantFinsupp a) =
      Finsupp.linearCombination (ZMod 2) v a := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i a =>
    rw [show constantFinsupp (Finsupp.single i a) =
        Finsupp.single i (algebraMap (ZMod 2) (WordAlgebra E) a) by simp [constantFinsupp],
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact algebraMap_smul (WordAlgebra E) a (v i)

end DartLean.R163UGP

end

@[expose] public section

/-! The positive-degree entries of a minimal tuple are independent modulo
its constant entries and the linear relations. -/

namespace DartLean.R163UGP

variable {E X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

omit [DecidableEq X] in
lemma ambientRow_homogeneous_const (v : X → WordAlgebra E)
    (h : ambientRowWeight v ≤ 1) (x : X) : Homogeneous 0 (v x) := by
  have hb := ambientRow_bounded v x
  rw [show ambientRowWeight v - 1 = 0 by omega] at hb
  exact hb.homogeneous_of_zero

/-- Left combinations of the constant rows of a tuple. -/
noncomputable def constantRowMap (v : I → X → WordAlgebra E) :
    (I → WordAlgebra E) →ₗ[WordAlgebra E] (X → WordAlgebra E) :=
  open Classical in Fintype.linearCombination (WordAlgebra E) fun i =>
    if ambientRowWeight (v i) ≤ 1 then v i else 0

omit [DecidableEq X] in
lemma const_row_mem_range (v : I → X → WordAlgebra E) (i : I)
    (h : ambientRowWeight (v i) ≤ 1) : v i ∈ LinearMap.range (constantRowMap v) := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  simp [constantRowMap, Fintype.linearCombination_apply_single, h]

private lemma exists_quotient_pivot {Y : Type*}
    (v : I → X → WordAlgebra E) (c : I → WordAlgebra E)
    (q : (X × E →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2))
    (hqC : ∀ (n : ℕ) (hn : 0 < n) (b : WordAlgebra E) (i : I),
      ambientRowWeight (v i) ≤ 1 → quotientPart n hn q (b • v i) = 0)
    (hkill : ∀ (n : ℕ) (hn : 0 < n), quotientPart n hn q (∑ j, c j • v j) = 0)
    (i : I) (hi : 1 < ambientRowWeight (v i)) (hci : c i ≠ 0) :
    ∃ (p : I) (b : I → WordAlgebra E) (hp : 0 < ambientRowWeight (v p) - 1),
      b p = 0 ∧
      (∀ y, BoundedDegree (ambientRowWeight (v p) - 1) ((v p - ∑ j, b j • v j) y)) ∧
      quotientPart (ambientRowWeight (v p) - 1) hp q (v p - ∑ j, b j • v j) = 0 := by
  classical
  let d := fun i : I => ambientRowWeight (v i) - 1
  let score (j : I) := if 1 < ambientRowWeight (v j) ∧ c j ≠ 0
    then (wordWeight (c j) - 1) + d j else 0
  let D := Finset.univ.sup score
  have hscore (j : I) : score j ≤ D := Finset.le_sup (Finset.mem_univ j)
  have hscorei : 0 < score i := by
    simp only [score, ite_eq_left (And.intro hi hci), d]
    omega
  have hD : 0 < D := lt_of_lt_of_le hscorei (hscore i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ ⟨i, Finset.mem_univ i⟩ score
  have hjgood : 1 < ambientRowWeight (v j) ∧ c j ≠ 0 := by
    by_contra h
    have hz : score j = 0 := ite_eq_right h
    change D = score j at hj
    omega
  let coeff (j : I) := if 1 < ambientRowWeight (v j) ∧ c j ≠ 0
    then homogeneousPart (D - d j) (c j) else 0
  let top (j : I) : Y →₀ WordAlgebra E :=
    if h : 1 < ambientRowWeight (v j) then quotientPart (d j) (by dsimp [d]; omega) q (v j) else 0
  have hgood (j : I) (hj : coeff j ≠ 0) : 1 < ambientRowWeight (v j) ∧ c j ≠ 0 := by
    by_contra hn
    exact hj (ite_eq_right hn)
  have hdLe (j : I) (hj : 1 < ambientRowWeight (v j) ∧ c j ≠ 0) :
      wordWeight (c j) - 1 + d j ≤ D := by
    simpa only [score, ite_eq_left hj] using hscore j
  have hcoeffj : coeff j ≠ 0 := by
    have he : D - d j = wordWeight (c j) - 1 := by
      change D = score j at hj
      simp only [score, ite_eq_left hjgood] at hj
      omega
    simpa only [coeff, ite_eq_left hjgood, he] using
      wordWeight_homogeneousPart_ne_zero hjgood.2
  have htop0 : (∑ j, coeff j • top j) = 0 := by
    have hz := hkill D hD
    rw [map_sum] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 1 < ambientRowWeight (v j) ∧ c j ≠ 0
    · have hle := hdLe j hj
      have hp := quotientPart_smul_of_bounds (D - d j) (d j) (by dsimp [d]; omega)
        q (c j) (v j) ((wordWeight_succ_bound _).mono (by omega)) (ambientRow_bounded _)
      have he : (D - d j) + d j = D := by omega
      simp only [he] at hp
      simpa only [coeff, ite_eq_left hj, top, dite_eq_left hj.1] using hp.symm
    · rw [show coeff j = 0 from ite_eq_right hj, zero_smul]
      by_cases h0 : c j = 0
      · simp [h0]
      · exact (hqC D hD _ _ (by exact Nat.le_of_not_gt (fun hh => hj ⟨hh, h0⟩))).symm
  let active := Finset.univ.filter fun i => coeff i ≠ 0
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image active d
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoeffj⟩⟩
  have hp0 : coeff p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hpp : 0 < d p := by have := (hgood p hp0).1; dsimp [d]; omega
  have hcoeff (j : I) : Homogeneous (D - d j) (coeff j) := by
    by_cases he : 1 < ambientRowWeight (v j) ∧ c j ≠ 0
    · simpa only [coeff, ite_eq_left he] using homogeneous_homogeneousPart (D - d j) (c j)
    · rw [show coeff j = 0 from ite_eq_right he]
      intro w hw
      simp at hw
  obtain ⟨b, hbp, hbl, hb⟩ := homogeneous_relation_pivot (fun i y => top i y) coeff d D
    hcoeff (fun j h => by have := hdLe j (hgood j h); omega)
    (fun y => by
      have he := congrArg (FunLike.evalLinearMap (WordAlgebra E) (Y →₀ WordAlgebra E) y) htop0
      rw [map_sum, map_zero] at he
      exact he)
    p hp0 (fun i hi => hpmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  let x := v p - ∑ j, b j • v j
  have hxb (y : X) : BoundedDegree (d p) (x y) := by
    change BoundedDegree (d p) (v p y - (∑ j, b j • v j) y)
    rw [sub_eq_add_neg]
    apply (ambientRow_bounded (v p) y).add
    apply BoundedDegree.neg
    rw [Finset.sum_apply]
    apply BoundedDegree.sum
    intro j _
    by_cases hj : b j = 0
    · simp [hj, BoundedDegree]
    · obtain ⟨_, hd, hh⟩ := hbl j hj
      have h := hh.boundedDegree.mul (ambientRow_bounded (v j) y)
      have he : d p - d j + d j = d p := by omega
      rwa [he] at h
  have hxq : quotientPart (d p) hpp q x = 0 := by
    rw [show x = v p - ∑ j, b j • v j from rfl, map_sub, map_sum, sub_eq_zero]
    have hpv : 1 < ambientRowWeight (v p) := (hgood p hp0).1
    rw [← show top p = quotientPart (d p) hpp q (v p) from dite_eq_left hpv]
    apply Finsupp.ext
    intro y
    rw [hb y]
    rw [show (∑ j, quotientPart (d p) hpp q (b j • v j)) y =
        ∑ j, (quotientPart (d p) hpp q (b j • v j)) y from
      map_sum (FunLike.evalLinearMap (WordAlgebra E) (Y →₀ WordAlgebra E) y) _ _]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : b j = 0
    · simp [hj]
    · obtain ⟨hcj, hd, hh⟩ := hbl j hj
      have hjg := (hgood j hcj).1
      have he : d p - d j + d j = d p := by omega
      have hp' := quotientPart_smul_of_bounds (d p - d j) (d j) (by dsimp [d]; omega)
        q (b j) (v j) hh.boundedDegree (ambientRow_bounded _)
      simp only [he, hh.part_eq, ← show top j = _ from dite_eq_left hjg] at hp'
      exact (congrArg (FunLike.evalLinearMap (WordAlgebra E) (Y →₀ WordAlgebra E) y) hp').symm
  exact ⟨p, b, hpp, hbp, hxb, hxq⟩

omit [DecidableEq X] in
lemma reduced_rows_coefficients (K : Set (X → WordAlgebra E))
    (hK : ∀ r ∈ K, ∀ x, Homogeneous 1 (r x))
    (v : I → X → WordAlgebra E)
    (hmin : ∀ i (b : I → WordAlgebra E) (r : X → WordAlgebra E), b i = 0 →
      r ∈ Submodule.span (WordAlgebra E) K →
      ambientRowWeight (v i - ∑ j, b j • v j - r) ≥ ambientRowWeight (v i))
    (c : I → WordAlgebra E) (z : X → WordAlgebra E) (hz0 : ambientRowWeight z ≤ 1)
    (hc : (∑ j, c j • v j) - z ∈ Submodule.span (WordAlgebra E) K ⊔ LinearMap.range (constantRowMap v)) :
    ∀ i, 1 < ambientRowWeight (v i) → c i = 0 := by
  classical
  let d := fun i : I => ambientRowWeight (v i) - 1
  let C := LinearMap.range (constantRowMap v)
  let N := Submodule.span (WordAlgebra E) K
  let W := K ∪ Set.range (fun p : {i // ambientRowWeight (v i) ≤ 1} × E =>
    MonoidAlgebra.single (FreeMonoid.of p.2) (1 : ZMod 2) • v p.1.val)
  have hW (x : X → WordAlgebra E) (hx : x ∈ W) : ∀ i, Homogeneous 1 (x i) := by
    rcases hx with hk | ⟨⟨i, a⟩, rfl⟩
    · exact hK _ hk
    · exact single_letter_smul_const a _ (ambientRow_homogeneous_const _ i.property)
  have hWspan : Submodule.span (WordAlgebra E) W ≤ N ⊔ C := by
    apply Submodule.span_le.mpr
    rintro x (hx | ⟨⟨i, a⟩, rfl⟩)
    · exact (le_sup_left : N ≤ N ⊔ C) (Submodule.subset_span hx)
    · exact (le_sup_right : C ≤ N ⊔ C) (C.smul_mem _ (const_row_mem_range v _ i.property))
  let S := Submodule.span (ZMod 2) (linearRowCoords (E := E) '' W)
  obtain ⟨Y, q, hq⟩ := exists_scalar_quotient_coords S
  have hqW (x : X → WordAlgebra E) (h : x ∈ W) : q (linearRowCoords x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hq]
    exact Submodule.subset_span ⟨x, h, rfl⟩
  have hqC (n : ℕ) (hn : 0 < n) (b : WordAlgebra E) (i : I) (hi : ambientRowWeight (v i) ≤ 1) :
      quotientPart n hn q (b • v i) = 0 :=
    quotientPart_smul_of_const n hn q b _ (ambientRow_homogeneous_const _ hi)
      (fun a => hqW _ (Or.inr ⟨(⟨i, hi⟩, a), rfl⟩))
  have hkill (n : ℕ) (hn : 0 < n) (x : X → WordAlgebra E) (hx : x ∈ N ⊔ C) :
      quotientPart n hn q x = 0 := by
    obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, quotientPart_zero_of_mem_span n hn q K
      (fun y hy b => quotientPart_smul_of_linear n hn q b y (hK y hy)
        (hqW y (Or.inl hy))) hr, zero_add]
    obtain ⟨b, rfl⟩ := hs
    simp only [constantRowMap, Fintype.linearCombination_apply, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : ambientRowWeight (v j) ≤ 1
    · rw [ite_eq_left hj, hqC n hn (b j) j hj]
    · simp [hj]
  intro i hi
  by_contra hci
  have hkill' (n : ℕ) (hn : 0 < n) : quotientPart n hn q (∑ j, c j • v j) = 0 := by
    have hz := hkill n hn _ hc
    rw [map_sub, show quotientPart n hn q z = 0 by
      rw [quotientPart_apply, rowPartCoords_eq_zero_of_bounds 0 n hn hn z
        (fun y => (ambientRow_homogeneous_const z hz0 y).boundedDegree), map_zero], sub_zero] at hz
    exact hz
  obtain ⟨p, b, hpp, hbp, hxb, hxq⟩ := exists_quotient_pivot v c q hqC hkill' i hi hci
  let x := v p - ∑ j, b j • v j
  have hxspan : rowPart (d p) x ∈ N ⊔ C := by
    apply hWspan
    apply liftRelations_span_le W hW
    change rowPart (d p) x ∈ liftRelations S
    rw [← hq]
    exact (quotientPart_eq_zero_iff _ _ _ _).mp hxq
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hxspan
  obtain ⟨a, ha⟩ := hs
  let a' : I → WordAlgebra E := fun i => if ambientRowWeight (v i) ≤ 1 then a i else 0
  have ha' : ∑ i, a' i • v i = s := by
    rw [← ha, constantRowMap, Fintype.linearCombination_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : ambientRowWeight (v i) ≤ 1 <;> simp [a', hi]
  have hpp' : ¬ ambientRowWeight (v p) ≤ 1 := by omega
  have ha'p : (b + a') p = 0 := by simp [Pi.add_apply, hbp, a', hpp']
  have heq : v p - ∑ j, (b + a') j • v j - r = x - rowPart (d p) x := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha', ← hrs, x]
    abel
  have hxb' (y : X) : BoundedDegree (d p) ((x - rowPart (d p) x) y) := by
    change BoundedDegree (d p) (x y - homogeneousPart (d p) (x y))
    rw [sub_eq_add_neg]
    exact (hxb y).add ((homogeneous_homogeneousPart (d p) (x y)).boundedDegree.neg)
  have hpart : rowPart (d p) (x - rowPart (d p) x) = 0 := by rw [map_sub, rowPart_part, sub_self]
  have hw := ambientRowWeight_le_of_part_zero (d p) _ hxb' hpart
  have hmin' := hmin p (b + a') r ha'p hr
  rw [heq] at hmin'
  dsimp [d] at hw hmin'
  omega

end DartLean.R163UGP

end

@[expose] public section

/-! Compare tuples after reduction to their constant and positive rows. -/

namespace DartLean.R163UGP

section MatchTuples

variable {R P Q M : Type*} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]

/-- Lift a common range identification to an equivalence, given an equivalence
of summands containing both kernels and agreeing on their images. -/
lemma exists_equiv_of_ker_le [Module.Projective R P] (f : P →ₗ[R] M) (g : Q →ₗ[R] M)
    (S S' : Submodule R P) (T : Submodule R Q) (hS : IsCompl S S')
    (e : S ≃ₗ[R] T) (he : ∀ s : S, g (e s) = f s)
    (hkerf : LinearMap.ker f ≤ S) (hkerg : LinearMap.ker g ≤ T)
    (hrange : LinearMap.range f = LinearMap.range g) :
    ∃ u : P ≃ₗ[R] Q, g.comp u.toLinearMap = f := by
  let f' := (LinearEquiv.ofEq _ _ hrange).toLinearMap.comp f.rangeRestrict
  obtain ⟨L, hL⟩ := Module.projective_lifting_property g.rangeRestrict f' g.surjective_rangeRestrict
  have hl (x : P) : g (L x) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hL x)
  let p := S.projectionOnto S' hS
  let u := L + (T.subtype.comp e.toLinearMap).comp p - (L.comp S.subtype).comp p
  have hu (x : P) : g (u x) = f x := by
    change g (L x + (e (p x) : Q) - L (p x)) = f x
    rw [map_sub, map_add, hl, he, hl, add_sub_cancel_right]
  have hs (s : S) : u s = e s := by
    have hp : p (s : P) = s := Submodule.projectionOnto_apply_left hS s
    change L s + (e (p s) : Q) - L (p s) = (e s : Q)
    rw [hp, add_comm, add_sub_cancel_right]
  have hinj : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro x hx
    have hxs : x ∈ S := hkerf (LinearMap.mem_ker.mpr (by rw [← hu, hx, map_zero]))
    have hzero : e ⟨x, hxs⟩ = 0 := Subtype.ext ((hs ⟨x, hxs⟩).symm.trans hx)
    exact congrArg Subtype.val (e.injective (hzero.trans e.map_zero.symm))
  have hsurj : Function.Surjective u := by
    intro y
    have hgy : g y ∈ LinearMap.range f := hrange.symm ▸ LinearMap.mem_range_self g y
    obtain ⟨x, hx⟩ := hgy
    have hdiff : y - u x ∈ T := hkerg (LinearMap.mem_ker.mpr (by
      rw [map_sub, hu, hx, sub_self]))
    obtain ⟨s, hs'⟩ := e.surjective ⟨y - u x, hdiff⟩
    refine ⟨s + x, ?_⟩
    rw [map_add, hs, hs', Submodule.coe_mk, sub_add_cancel]
  refine ⟨LinearEquiv.ofBijective u ⟨hinj, hsurj⟩, ?_⟩
  ext x
  exact hu x

end MatchTuples



section ScalarChanges

variable {E J I M : Type*} [AddCommGroup M]
  [Module (ZMod 2) M] [Module (WordAlgebra E) M] [IsScalarTower (ZMod 2) (WordAlgebra E) M]

/-- A change between scalar bases extends to a comparison of their free
coefficient spaces, preserving combinations in the ambient module. -/
private lemma exists_extend_basis_change (v : I → M) (w : J → M)
    (hv : Function.Injective (Finsupp.linearCombination (ZMod 2) v))
    (hw : Function.Injective (Finsupp.linearCombination (ZMod 2) w))
    (hr : LinearMap.range (Finsupp.linearCombination (ZMod 2) v) =
      LinearMap.range (Finsupp.linearCombination (ZMod 2) w)) :
    ∃ e : (I →₀ WordAlgebra E) ≃ₗ[WordAlgebra E] (J →₀ WordAlgebra E),
      (Finsupp.linearCombination (WordAlgebra E) w).comp e.toLinearMap =
        Finsupp.linearCombination (WordAlgebra E) v := by
  let a := LinearEquiv.ofInjective (Finsupp.linearCombination (ZMod 2) v) hv
  let b := LinearEquiv.ofInjective (Finsupp.linearCombination (ZMod 2) w) hw
  let e₀ := a.trans ((LinearEquiv.ofEq _ _ hr).trans b.symm)
  have he (x : I →₀ ZMod 2) :
      Finsupp.linearCombination (ZMod 2) w (e₀ x) = Finsupp.linearCombination (ZMod 2) v x := by
    have hh : b (e₀ x) = (LinearEquiv.ofEq _ _ hr) (a x) := by simp [e₀]
    exact congrArg Subtype.val hh
  refine ⟨extendWordEquiv e₀, ?_⟩
  apply Finsupp.lhom_ext
  intro i c
  change Finsupp.linearCombination (WordAlgebra E) w
    (extendWordScalars e₀.toLinearMap (Finsupp.single i c)) =
      Finsupp.linearCombination (WordAlgebra E) v (Finsupp.single i c)
  rw [extendWordScalars, Finsupp.linearCombination_single, map_smul, linearCombination_constantFinsupp,
    show e₀.toLinearMap (Finsupp.single i 1) = e₀ (Finsupp.single i 1) from rfl, he,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul]

end ScalarChanges

section SupportedChanges

variable {F I M : Type*} [Ring F] [AddCommGroup M] [Module F M]

private lemma comp_extendSupportedRow [DecidableEq I] (p : I → Prop) (f : (I → F) →ₗ[F] M)
    (v : {i // p i} → M) (hv : ∀ i, f (Pi.single i.val 1) = v i) :
    f.comp (extendSupportedRow p) = Finsupp.linearCombination F v := by
  classical
  apply Finsupp.lhom_ext
  intro i c
  rw [LinearMap.comp_apply, extendSupportedRow_single, Finsupp.linearCombination_single,
    show Pi.single i.val c = c • (Pi.single i.val 1 : I → F) by
      ext j
      by_cases hj : j = i.val <;> simp [hj],
    map_smul, hv]

end SupportedChanges

section ReducedTuples

variable {E X I : Type*} [Fintype X] [Fintype I]

/-- The indices of a tuple whose rows have only a constant coefficient. -/
abbrev ConstIndices (v : I → X → WordAlgebra E) := {i // ambientRowWeight (v i) ≤ 1}

private lemma constSpan_of_reduced_relation (K : Set (X → WordAlgebra E))
    (hK : ∀ r ∈ K, ∀ x, Homogeneous 1 (r x))
    (v : I → X → WordAlgebra E)
    (hmin : ∀ i (b : I → WordAlgebra E) (r : X → WordAlgebra E), b i = 0 →
      r ∈ Submodule.span (WordAlgebra E) K →
      ambientRowWeight (v i - ∑ j, b j • v j - r) ≥ ambientRowWeight (v i))
    (c : I → WordAlgebra E) (z : X → WordAlgebra E) (hz : ambientRowWeight z ≤ 1)
    (hc : (∑ j, c j • v j) - z ∈ Submodule.span (WordAlgebra E) K) :
    z ∈ Submodule.span (ZMod 2) (Set.range fun i : ConstIndices v => v i.val) := by
  classical
  have hzero := reduced_rows_coefficients K hK v hmin c z hz
    ((le_sup_left : Submodule.span (WordAlgebra E) K ≤
      Submodule.span (WordAlgebra E) K ⊔ (constantRowMap v).range) hc)
  have h := rowAugmentation_eq_zero_of_mem_span hK _ hc
  rw [map_sub, sub_eq_zero] at h
  have he : z = ∑ j : I, wordAugmentation (c j) • v j := by
    have h' := congrArg (embedConstantRow (E := E)) h.symm
    rw [embedConstantRow_rowAugmentation_of_homogeneous z (ambientRow_homogeneous_const z hz),
      map_sum, map_sum] at h'
    refine h'.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [rowAugmentation_smul, map_smul]
    by_cases hi : ambientRowWeight (v i) ≤ 1
    · rw [embedConstantRow_rowAugmentation_of_homogeneous _ (ambientRow_homogeneous_const _ hi)]
    · rw [hzero i (Nat.lt_of_not_ge hi), map_zero, zero_smul, zero_smul]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases h : ambientRowWeight (v i) ≤ 1
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩)
  · rw [hzero i (Nat.lt_of_not_ge h), map_zero, zero_smul]
    exact Submodule.zero_mem _

private lemma constSpan_le_of_range_le [DecidableEq I] (K : Set (X → WordAlgebra E))
    (hK : ∀ r ∈ K, ∀ x, Homogeneous 1 (r x))
    (v w : I → X → WordAlgebra E)
    (f g : (I → WordAlgebra E) →ₗ[WordAlgebra E]
      ((X → WordAlgebra E) ⧸ Submodule.span (WordAlgebra E) K))
    (hv : ∀ i, (Submodule.span (WordAlgebra E) K).mkQ (v i) = f (Pi.single i 1))
    (hw : ∀ i, (Submodule.span (WordAlgebra E) K).mkQ (w i) = g (Pi.single i 1))
    (hmin : ∀ i (b : I → WordAlgebra E) (r : X → WordAlgebra E), b i = 0 →
      r ∈ Submodule.span (WordAlgebra E) K →
      ambientRowWeight (w i - ∑ j, b j • w j - r) ≥ ambientRowWeight (w i))
    (hr : LinearMap.range f ≤ LinearMap.range g) :
    Submodule.span (ZMod 2) (Set.range fun i : ConstIndices v => v i.val) ≤
      Submodule.span (ZMod 2) (Set.range fun i : ConstIndices w => w i.val) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hf : (Submodule.span (WordAlgebra E) K).mkQ (v i) ∈ LinearMap.range f :=
    ⟨Pi.single i.val 1, (hv i).symm⟩
  obtain ⟨c, hc⟩ := hr hf
  have he : (∑ j, c j • w j) - v i ∈ Submodule.span (WordAlgebra E) K := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (Submodule.span (WordAlgebra E) K).mkQ _ = _
    rw [map_sub, map_sum, sub_eq_zero, ← hc, linearMap_on_rows g c]
    simp only [map_smul, hw]
  exact constSpan_of_reduced_relation K hK w hmin c (v i) i.property he

private lemma reduced_ker_le [DecidableEq I] (K : Set (X → WordAlgebra E))
    (hK : ∀ r ∈ K, ∀ x, Homogeneous 1 (r x))
    (v : I → X → WordAlgebra E)
    (f : (I → WordAlgebra E) →ₗ[WordAlgebra E]
      ((X → WordAlgebra E) ⧸ Submodule.span (WordAlgebra E) K))
    (hv : ∀ i, (Submodule.span (WordAlgebra E) K).mkQ (v i) = f (Pi.single i 1))
    (hmin : ∀ i (b : I → WordAlgebra E) (r : X → WordAlgebra E), b i = 0 →
      r ∈ Submodule.span (WordAlgebra E) K →
      ambientRowWeight (v i - ∑ j, b j • v j - r) ≥ ambientRowWeight (v i)) :
    LinearMap.ker f ≤ LinearMap.range (extendSupportedRow (fun i => ambientRowWeight (v i) ≤ 1)) := by
  intro c hc
  have hc0 : (∑ j, c j • v j) - 0 ∈ Submodule.span (WordAlgebra E) K := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (Submodule.span (WordAlgebra E) K).mkQ _ = 0
    rw [sub_zero, map_sum]
    simpa only [map_smul, hv, ← linearMap_on_rows f c] using LinearMap.mem_ker.mp hc
  have hz : ambientRowWeight (0 : X → WordAlgebra E) ≤ 1 := by
    refine (ambientRowWeight_le_iff _ _).mpr fun i => ?_
    exact (wordWeight_eq_zero.mpr rfl).le.trans (Nat.zero_le _)
  have hp := reduced_rows_coefficients K hK v hmin c 0 hz
    ((le_sup_left : Submodule.span (WordAlgebra E) K ≤
      Submodule.span (WordAlgebra E) K ⊔ (constantRowMap v).range) hc0)
  exact (mem_range_extendSupportedRow _ _).mpr fun i hi => hp i (Nat.lt_of_not_ge hi)

private lemma compare_reduced [DecidableEq I] (K : Set (X → WordAlgebra E))
    (hK : ∀ r ∈ K, ∀ x, Homogeneous 1 (r x))
    (v w : I → X → WordAlgebra E)
    (f g : (I → WordAlgebra E) →ₗ[WordAlgebra E]
      ((X → WordAlgebra E) ⧸ Submodule.span (WordAlgebra E) K))
    (hv : ∀ i, (Submodule.span (WordAlgebra E) K).mkQ (v i) = f (Pi.single i 1))
    (hw : ∀ i, (Submodule.span (WordAlgebra E) K).mkQ (w i) = g (Pi.single i 1))
    (hminv : ∀ i (b : I → WordAlgebra E) (r : X → WordAlgebra E), b i = 0 →
      r ∈ Submodule.span (WordAlgebra E) K →
      ambientRowWeight (v i - ∑ j, b j • v j - r) ≥ ambientRowWeight (v i))
    (hminw : ∀ i (b : I → WordAlgebra E) (r : X → WordAlgebra E), b i = 0 →
      r ∈ Submodule.span (WordAlgebra E) K →
      ambientRowWeight (w i - ∑ j, b j • w j - r) ≥ ambientRowWeight (w i))
    (hIv : Function.Injective (Finsupp.linearCombination (ZMod 2) (fun i : ConstIndices v => v i.val)))
    (hIw : Function.Injective (Finsupp.linearCombination (ZMod 2) (fun i : ConstIndices w => w i.val)))
    (hr : LinearMap.range f = LinearMap.range g) :
    ∃ e : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E),
      g.comp e.toLinearMap = f := by
  let p (i : I) := ambientRowWeight (v i) ≤ 1
  let q (i : I) := ambientRowWeight (w i) ≤ 1
  let N := Submodule.span (WordAlgebra E) K
  have hr0 : LinearMap.range (Finsupp.linearCombination (ZMod 2) (fun i : ConstIndices v => v i.val)) =
      LinearMap.range (Finsupp.linearCombination (ZMod 2) (fun i : ConstIndices w => w i.val)) := by
    rw [Finsupp.range_linearCombination, Finsupp.range_linearCombination]
    exact le_antisymm (constSpan_le_of_range_le K hK v w f g hv hw hminw hr.le)
      (constSpan_le_of_range_le K hK w v g f hw hv hminv hr.ge)
  obtain ⟨e, he⟩ := exists_extend_basis_change (E := E) _ _ hIv hIw hr0
  let ex := LinearEquiv.ofInjective (extendSupportedRow (R := WordAlgebra E) p) (extendSupportedRow_injective p)
  let ey := LinearEquiv.ofInjective (extendSupportedRow (R := WordAlgebra E) q) (extendSupportedRow_injective q)
  have hcompv : f.comp (extendSupportedRow p) = N.mkQ.comp
      (Finsupp.linearCombination (WordAlgebra E) (fun i : ConstIndices v => v i.val)) := by
    rw [comp_extendSupportedRow p f _ (fun i => (hv i.val).symm)]
    exact Finsupp.linearCombination_linear_comp (WordAlgebra E) N.mkQ
  have hcompw : g.comp (extendSupportedRow q) = N.mkQ.comp
      (Finsupp.linearCombination (WordAlgebra E) (fun i : ConstIndices w => w i.val)) := by
    rw [comp_extendSupportedRow q g _ (fun i => (hw i.val).symm)]
    exact Finsupp.linearCombination_linear_comp (WordAlgebra E) N.mkQ
  let e' := ex.symm.trans (e.trans ey)
  have hcomp (s : LinearMap.range (extendSupportedRow (R := WordAlgebra E) p)) :
      g (e' s) = f s := by
    change g (extendSupportedRow q (e (ex.symm s))) = f s
    have hv' := LinearMap.congr_fun hcompv (ex.symm s)
    have hw' := LinearMap.congr_fun hcompw (e (ex.symm s))
    change f (extendSupportedRow p (ex.symm s)) = _ at hv'
    change g (extendSupportedRow q (e (ex.symm s))) = _ at hw'
    have hs : extendSupportedRow p (ex.symm s) = s :=
      congrArg Subtype.val (ex.apply_symm_apply s)
    rw [hs] at hv'
    rw [hw', hv']
    exact congrArg N.mkQ (LinearMap.congr_fun he (ex.symm s))
  let _ : Module.Projective (WordAlgebra E) (I → WordAlgebra E) :=
    Module.Projective.of_basis (Pi.basisFun (WordAlgebra E) I)
  exact exists_equiv_of_ker_le f g _ _ _ (extendSupportedRow_isCompl p) e' hcomp
    (reduced_ker_le K hK v f hv hminv) (reduced_ker_le K hK w g hw hminw) hr

omit [Fintype I] in
private lemma aug_lifts_independent [Finite I] [DecidableEq I]
    (φ : (X → WordAlgebra E) →ₗ[ZMod 2] (I → ZMod 2))
    (e : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E))
    (v : I → X → WordAlgebra E)
    (hv : ∀ i, φ (v i) = rowAugmentation (e (Pi.single i 1))) :
    Function.Injective (Finsupp.linearCombination (ZMod 2) (fun i : ConstIndices v => v i.val)) := by
  classical
  obtain ⟨e₀, he₀⟩ := rowAugmentation_linearEquiv e
  let p (i : I) := ambientRowWeight (v i) ≤ 1
  have haug (i : I) : rowAugmentation (Pi.single i (1 : WordAlgebra E)) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have hlin : φ.comp (Finsupp.linearCombination (ZMod 2) (fun i : ConstIndices v => v i.val)) =
      e₀.toLinearMap.comp (extendSupportedRow p) := by
    rw [← Finsupp.linearCombination_linear_comp, comp_extendSupportedRow p e₀.toLinearMap
      (fun i => φ (v i.val)) (fun i => ((hv i.val).trans ((he₀ _).trans (congrArg e₀ (haug i.val)))).symm)]
    rfl
  intro a b hab
  apply extendSupportedRow_injective p
  apply e₀.injective
  exact (LinearMap.congr_fun hlin a).symm.trans ((congrArg φ hab).trans (LinearMap.congr_fun hlin b))

omit [Fintype X] [Fintype I] in
/-- Equal-range tuples in a linearly presented row module are equivalent
when their degree-zero projections detect the full coefficient row. -/
theorem exists_equiv_of_augmented_ranges [Finite X] [Finite I] (K : Set (X → WordAlgebra E))
    (hK : ∀ r ∈ K, ∀ x, Homogeneous 1 (r x))
    (f g : (I → WordAlgebra E) →ₗ[WordAlgebra E]
      ((X → WordAlgebra E) ⧸ Submodule.span (WordAlgebra E) K))
    (φ : (X → WordAlgebra E) →ₗ[ZMod 2] (I → ZMod 2))
    (hf : ∀ x y, (Submodule.span (WordAlgebra E) K).mkQ y = f x → φ y = rowAugmentation x)
    (hg : ∀ x y, (Submodule.span (WordAlgebra E) K).mkQ y = g x → φ y = rowAugmentation x)
    (hr : LinearMap.range f = LinearMap.range g) :
    ∃ e : (I → WordAlgebra E) ≃ₗ[WordAlgebra E] (I → WordAlgebra E),
      g.comp e.toLinearMap = f := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let N := Submodule.span (WordAlgebra E) K
  obtain ⟨e, v, hv, hminv⟩ := exists_minimal_lifts N f
  obtain ⟨d, w, hw, hminw⟩ := exists_minimal_lifts N g
  have hI := aug_lifts_independent φ e v (fun i => hf _ _ (hv i))
  have hJ := aug_lifts_independent φ d w (fun i => hg _ _ (hw i))
  have hr' : LinearMap.range (f.comp e.toLinearMap) = LinearMap.range (g.comp d.toLinearMap) := by
    rwa [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr d.surjective)]
  obtain ⟨u, hu⟩ := compare_reduced K hK v w (f.comp e.toLinearMap) (g.comp d.toLinearMap)
    hv hw hminv hminw hI hJ hr'
  refine ⟨e.symm.trans (u.trans d), ?_⟩
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun hu (e.symm x)
  change g (d (u (e.symm x))) = f (e (e.symm x)) at h
  rw [e.apply_symm_apply] at h
  exact h

end ReducedTuples


end DartLean.R163UGP

end
