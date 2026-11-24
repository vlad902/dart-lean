module

public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! # Corner compression for the R_163 unit descent

The chosen coordinate of each row or column is indexed by its vertex.
An invertible matrix acting as the identity on the other coordinate vectors
has an invertible compression to the chosen principal block.
-/

namespace DartLean.R163UGP

open Matrix

variable {I J L V F : Type*}

/-- Select the coordinate of a label given by its vertex. -/
def select (v : I → V) : I ↪ I × V :=
  ⟨fun i => (i, v i), fun _ _ h => congrArg Prod.fst h⟩

/-- Compress a matrix to the chosen coordinate at each label. -/
def compress (v : I → V) (w : J → V) (A : Matrix (I × V) (J × V) F) : Matrix I J F :=
  A.submatrix (select v) (select w)

@[simp]
lemma compress_apply (v : I → V) (w : J → V) (A : Matrix (I × V) (J × V) F) (i : I) (j : J) :
    compress v w A i j = A (i, v i) (j, w j) := rfl

variable [Ring F]

@[simp]
lemma compress_add (v : I → V) (w : J → V) (A B : Matrix (I × V) (J × V) F) :
    compress v w (A + B) = compress v w A + compress v w B := rfl

@[simp]
lemma compress_one [DecidableEq I] [DecidableEq V] (v : I → V) :
    compress v v (1 : Matrix (I × V) (I × V) F) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [Prod.mk.injEq, h]

variable [Fintype J] [Fintype V]

lemma compress_mul_of_left (v : I → V) (w : J → V) (u : L → V)
    (A : Matrix (I × V) (J × V) F) (B : Matrix (J × V) (L × V) F)
    (hA : ∀ (i : I) (j : J) (q : V), q ≠ w j → A (i, v i) (j, q) = 0) :
    compress v u (A * B) = compress v w A * compress w u B := by
  classical
  ext i j
  simp only [compress_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_eq_single (w k) (fun q _ hq => by rw [hA i k q hq, zero_mul])
    (fun h => False.elim (h (Finset.mem_univ _)))

lemma compress_mul_of_right (v : I → V) (w : J → V) (u : L → V)
    (A : Matrix (I × V) (J × V) F) (B : Matrix (J × V) (L × V) F)
    (hB : ∀ (j : J) (q : V) (l : L), q ≠ w j → B (j, q) (l, u l) = 0) :
    compress v u (A * B) = compress v w A * compress w u B := by
  classical
  ext i j
  simp only [compress_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_eq_single (w k) (fun q _ hq => by rw [hB k q j hq, mul_zero])
    (fun h => False.elim (h (Finset.mem_univ _)))

/-- The matrix fixes the standard basis vectors at unselected column coordinates. -/
def FixesComplement [DecidableEq J] [DecidableEq V] (v : J → V)
    (A : Matrix (J × V) (J × V) F) : Prop :=
  ∀ (j : J) (q : V), q ≠ v j → ∀ i, A i (j, q) = (1 : Matrix (J × V) (J × V) F) i (j, q)

omit [Fintype J] [Fintype V] in
lemma FixesComplement.selected_zero [DecidableEq J] [DecidableEq V] {v : J → V}
    {A : Matrix (J × V) (J × V) F} (hA : FixesComplement v A)
    (i j : J) (q : V) (hq : q ≠ v j) : A (i, v i) (j, q) = 0 := by
  rw [hA j q hq]
  rw [Matrix.one_apply_ne]
  rintro h
  obtain rfl : i = j := congrArg Prod.fst h
  exact hq (congrArg Prod.snd h).symm

lemma FixesComplement.of_mul_eq_one [DecidableEq J] [DecidableEq V] {v : J → V}
    {A B : Matrix (J × V) (J × V) F} (hA : FixesComplement v A) (h : B * A = 1) :
    FixesComplement v B := by
  intro j q hq i
  have he : (B * A) i (j, q) = (B * (1 : Matrix (J × V) (J × V) F)) i (j, q) := by
    simp only [Matrix.mul_apply, hA j q hq]
  rw [h, mul_one] at he
  exact he.symm

lemma isUnit_compress [DecidableEq J] [DecidableEq V] {v : J → V}
    {A : Matrix (J × V) (J × V) F} (hA : FixesComplement v A) (hU : IsUnit A) :
    IsUnit (compress v v A) := by
  obtain ⟨a, rfl⟩ := hU
  have hB := hA.of_mul_eq_one a.inv_val
  refine ⟨⟨compress v v a.val, compress v v a.inv, ?_, ?_⟩, rfl⟩
  · rw [← compress_mul_of_left v v v _ _ hA.selected_zero, a.val_inv, compress_one]
  · rw [← compress_mul_of_left v v v _ _ hB.selected_zero, a.inv_val, compress_one]


variable [DecidableEq V]

/-- Expand a rectangular matrix by applying a homomorphism to each entry. -/
def expand (φ : F →+* Matrix V V F) (A : Matrix I L F) :
    Matrix (I × V) (L × V) F :=
  Matrix.comp I L V V F (A.map φ)

@[simp]
lemma expand_apply (φ : F →+* Matrix V V F) (A : Matrix I L F)
    (i : I × V) (j : L × V) : expand φ A i j = φ (A i.1 j.1) i.2 j.2 := rfl

@[simp]
lemma expand_add (φ : F →+* Matrix V V F) (A B : Matrix I L F) :
    expand φ (A + B) = expand φ A + expand φ B := by
  ext i j
  exact congrFun (congrFun (map_add φ _ _) i.2) j.2

@[simp]
lemma expand_mul (φ : F →+* Matrix V V F) (A : Matrix I J F) (B : Matrix J L F) :
    expand φ (A * B) = expand φ A * expand φ B := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, map_sum]

omit [Fintype J] in
@[simp]
lemma expand_one [DecidableEq J] (φ : F →+* Matrix V V F) :
    expand φ (1 : Matrix J J F) = 1 :=
  by
    ext ⟨i, q⟩ ⟨j, r⟩
    by_cases h : i = j
    · subst j
      simp [Matrix.one_apply, Prod.mk.injEq]
    · simp [Prod.mk.injEq, h]

omit [Fintype J] in
lemma fixesComplement_add_mul [DecidableEq J] [Fintype L]
    (v : J → V) (A : Matrix (J × V) (L × V) F) (B : Matrix (L × V) (J × V) F)
    (hB : ∀ (i : L × V) (j : J) (q : V), q ≠ v j → B i (j, q) = 0) :
    FixesComplement v ((1 : Matrix (J × V) (J × V) F) + A * B) := by
  intro j q hq i
  simp [Matrix.mul_apply, hB _ j q hq]

/-- The matrix substitution produces an invertible multiplier after compression. -/
lemma compress_multiplier [DecidableEq J] [Fintype L]
    (φ : F →+* Matrix V V F) (v : J → V) (w : L → V)
    (T : Matrix L J F) (Y : Matrix J L F) (A B : Matrix J L F)
    (hT : ∀ i j q, q ≠ v j → expand φ T i (j, q) = 0)
    (hTr : ∀ i q j, q ≠ w i → expand φ T (i, q) (j, v j) = 0)
    (hTc : compress w v (expand φ T) = T)
    (hB : ∀ i q j, q ≠ v i → expand φ B (i, q) (j, w j) = 0)
    (hBc : compress v w (expand φ B) = B)
    (hAc : compress v w (expand φ A) = A)
    (hU : IsUnit (1 + Y * T)) (hAB : (1 + Y * T) * B = A) :
    let Yc := compress v w (expand φ Y)
    IsUnit (1 + Yc * T) ∧ (1 + Yc * T) * B = A := by
  dsimp
  have hFix : FixesComplement v (expand φ (1 + Y * T)) := by
    rw [expand_add, expand_one, expand_mul]
    exact fixesComplement_add_mul v _ _ hT
  have hdiag : compress v v (expand φ (1 + Y * T)) =
      1 + compress v w (expand φ Y) * T := by
    rw [expand_add, expand_one, expand_mul, compress_add, compress_one,
      compress_mul_of_right v w v _ _ hTr, hTc]
  have hUE : IsUnit (expand φ (1 + Y * T)) :=
    hU.map ((Matrix.compRingEquiv J V F).toRingHom.comp φ.mapMatrix)
  constructor
  · rw [← hdiag]
    exact isUnit_compress hFix hUE
  · rw [← hdiag, ← hBc, ← compress_mul_of_right v v w _ _ hB,
      ← expand_mul, hAB, hAc]

end DartLean.R163UGP

end

@[expose] public section

/-! # Path substitution in a free algebra

Replace each free letter by the corresponding matrix unit times that
letter. Selected entries then read off the composable words with the
prescribed endpoints, including the empty word.
-/

namespace DartLean.R163UGP

open Matrix

variable {E V : Type*}

/-- The free algebra on the junction variables, in its word basis. -/
abbrev WordAlgebra (E : Type*) := MonoidAlgebra (ZMod 2) (FreeMonoid E)

def Connects (src dst : E → V) : V → List E → V → Prop
  | x, [], y => x = y
  | x, a :: l, y => x = src a ∧ Connects src dst (dst a) l y

lemma connects_cons {src dst : E → V} {x y : V} {a : E} {l : List E} :
    Connects src dst x (a :: l) y ↔ x = src a ∧ Connects src dst (dst a) l y := Iff.rfl

lemma connects_append {src dst : E → V} {x y : V} {l m : List E} :
    Connects src dst x (l ++ m) y ↔
      ∃ q, Connects src dst x l q ∧ Connects src dst q m y := by
  induction l generalizing x with
  | nil =>
    simp [Connects]
  | cons a l ih =>
    simp only [List.cons_append, Connects, ih]
    tauto

/-- All nonzero coefficients in a given entry have the specified endpoints. -/
def Supported (src dst : E → V) (x y : V) (f : WordAlgebra E) : Prop :=
  ∀ w ∈ f.coeff.support, Connects src dst x w.toList y

variable [Fintype V] [DecidableEq V]

/-- Substitute the labeled matrix unit for each letter. -/
noncomputable def pathSubst (src dst : E → V) : WordAlgebra E →+* Matrix V V (WordAlgebra E) :=
  MonoidAlgebra.liftNCRingHom (algebraMap (ZMod 2) _) (FreeMonoid.lift fun a =>
    Matrix.single (src a) (dst a) (MonoidAlgebra.of (ZMod 2) (FreeMonoid E) (.of a)))
      fun a _ => Algebra.commutes a _

private lemma single_mul_entry (i j : V) (a : WordAlgebra E)
    (B : Matrix V V (WordAlgebra E)) (x y : V) :
    (Matrix.single i j a * B) x y = if x = i then a * B j y else 0 := by
  by_cases h : x = i
  · subst x
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro q _ hq
      simp [Matrix.single, Ne.symm hq]
    · simp
  · simp [Matrix.mul_apply, Matrix.single, Ne.symm h, h]

private lemma pathLift_entry (src dst : E → V) (l : List E) (x y : V) :
    FreeMonoid.lift (fun a =>
      Matrix.single (src a) (dst a) (MonoidAlgebra.of (ZMod 2) (FreeMonoid E) (.of a)))
      (FreeMonoid.ofList l) x y =
      open Classical in if Connects src dst x l y then
        MonoidAlgebra.of (ZMod 2) (FreeMonoid E) (FreeMonoid.ofList l) else 0 := by
  classical
  induction l generalizing x with
  | nil =>
    rw [show FreeMonoid.ofList ([] : List E) = 1 from rfl, map_one, map_one]
    by_cases h : x = y <;> simp [Connects, Matrix.one_apply, h]
  | cons a l ih =>
    simp only [FreeMonoid.lift_ofList, List.map_cons, List.prod_cons, single_mul_entry]
    rw [← FreeMonoid.lift_ofList, ih]
    by_cases hx : x = src a
    · by_cases h : Connects src dst (dst a) l y
      · simp [Connects, hx, h, FreeMonoid.ofList_cons]
      · simp [Connects, hx, h]
    · simp [Connects, hx]

lemma pathSubst_single (src dst : E → V) (w : FreeMonoid E) (c : ZMod 2) (x y : V) :
    pathSubst src dst (MonoidAlgebra.single w c) x y =
      open Classical in if Connects src dst x w.toList y then MonoidAlgebra.single w c else 0 := by
  classical
  have hs := MonoidAlgebra.liftNCRingHom_single
    (algebraMap (ZMod 2) (Matrix V V (WordAlgebra E)))
    (FreeMonoid.lift fun a =>
      Matrix.single (src a) (dst a) (MonoidAlgebra.of (ZMod 2) (FreeMonoid E) (.of a)))
    (fun a b => (Algebra.commutes a _ : Commute (algebraMap (ZMod 2) (Matrix V V (WordAlgebra E)) a)
      (FreeMonoid.lift (fun a =>
        Matrix.single (src a) (dst a) (MonoidAlgebra.of (ZMod 2) (FreeMonoid E) (.of a))) b)))
    w c
  change pathSubst src dst (MonoidAlgebra.single w c) = _ at hs
  rw [hs, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply]
  have h := pathLift_entry src dst w.toList x y
  simp only [FreeMonoid.ofList_toList] at h
  rw [h]
  by_cases hw : Connects src dst x w.toList y <;>
    simp [hw, MonoidAlgebra.of_apply]

/-- Each entry of the substitution is a coefficient filter. -/
lemma pathSubst_coeff (src dst : E → V) (f : WordAlgebra E)
    (x y : V) (w : FreeMonoid E) :
    (pathSubst src dst f x y).coeff w =
      open Classical in if Connects src dst x w.toList y then f.coeff w else 0 := by
  classical
  induction f using MonoidAlgebra.induction_on with
  | of u =>
    rw [MonoidAlgebra.of_apply, pathSubst_single]
    by_cases h : u = w
    · subst u
      by_cases hw : Connects src dst x w.toList y <;> simp [hw]
    · by_cases hu : Connects src dst x u.toList y <;>
        by_cases hw : Connects src dst x w.toList y <;> simp [hu, hw, Ne.symm h]
  | add f g hf hg =>
    simp only [map_add, Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hf, hg]
    split <;> simp_all
  | smul c f hf =>
    rw [Algebra.smul_def, map_mul]
    have he : pathSubst src dst (algebraMap (ZMod 2) (WordAlgebra E) c) =
        algebraMap (ZMod 2) (Matrix V V (WordAlgebra E)) c := by
      change pathSubst src dst (MonoidAlgebra.single 1 c) = _
      simp [pathSubst]
    rw [he, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply,
      ← Algebra.smul_def, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, hf]
    split <;> simp_all

lemma pathSubst_supported (src dst : E → V) (f : WordAlgebra E) (x y : V) :
    Supported src dst x y (pathSubst src dst f x y) := by
  classical
  intro w hw
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hw) (by rw [pathSubst_coeff, ite_eq_right hn])

lemma pathSubst_eq_self (src dst : E → V) {f : WordAlgebra E} {x y : V}
    (hf : Supported src dst x y f) : pathSubst src dst f x y = f := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [pathSubst_coeff]
  by_cases hw : Connects src dst x w.toList y
  · exact ite_eq_left hw
  · rw [ite_eq_right hw]
    exact ((Finsupp.notMem_support_iff.mp fun h => hw (hf w h))).symm

lemma supported_of_pathSubst_eq (src dst : E → V) {f : WordAlgebra E} {x y : V}
    (hf : pathSubst src dst f x y = f) : Supported src dst x y f := by
  rw [← hf]
  exact pathSubst_supported src dst f x y

omit [Fintype V] [DecidableEq V] in
lemma connects_unique {src dst : E → V} {x y z t : V} {w : List E}
    (hne : w ≠ []) (h : Connects src dst x w y) (h' : Connects src dst z w t) :
    x = z ∧ y = t := by
  have hend : ∀ (l : List E) (a : V), Connects src dst a l y →
      Connects src dst a l t → y = t := by
    intro l
    induction l with
    | nil => intro a h h'; exact h.symm.trans h'
    | cons b l ih => intro a h h'; exact ih (dst b) h.2 h'.2
  cases w with
  | nil => exact (hne rfl).elim
  | cons a w => exact ⟨h.1.trans h'.1.symm, hend _ _ h.2 h'.2⟩

lemma pathSubst_zero_of_endpoints (src dst : E → V) {f : WordAlgebra E}
    {x y z t : V} (hf : Supported src dst x y f)
    (hne : z ≠ x ∨ t ≠ y) (hempty : f.coeff 1 = 0 ∨ z ≠ t) :
    pathSubst src dst f z t = 0 := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [pathSubst_coeff]
  change _ = 0
  by_cases hw : Connects src dst z w.toList t
  · rw [ite_eq_left hw]
    by_contra hc
    have ho := hf w (Finsupp.mem_support_iff.2 hc)
    by_cases hl : w.toList = []
    · have h1 : w = 1 := by
        rw [← FreeMonoid.ofList_toList w, hl]; rfl
      rcases hempty with he | he
      · exact hc (h1 ▸ he)
      · rw [hl] at hw
        exact he hw
    · obtain ⟨hz, ht⟩ := connects_unique hl hw ho
      exact hne.elim (fun h => h hz) fun h => h ht
  · exact ite_eq_right hw

section Matrices

variable {I J : Type*}

/-- Every entry of a matrix is supported on paths between its labels' vertices. -/
def PathMatrix (src dst : E → V) (v : I → V) (w : J → V)
    (A : Matrix I J (WordAlgebra E)) : Prop :=
  ∀ i j, Supported src dst (v i) (w j) (A i j)

omit [Fintype V] [DecidableEq V] in
lemma pathMatrix_add {src dst : E → V} {v : I → V} {w : J → V}
    {A B : Matrix I J (WordAlgebra E)}
    (hA : PathMatrix src dst v w A) (hB : PathMatrix src dst v w B) :
    PathMatrix src dst v w (A + B) := by
  intro i j u hu
  by_contra hc
  have ha : (A i j).coeff u = 0 := Finsupp.notMem_support_iff.mp fun h => hc (hA i j u h)
  have hb : (B i j).coeff u = 0 := Finsupp.notMem_support_iff.mp fun h => hc (hB i j u h)
  exact Finsupp.mem_support_iff.mp hu (by simp [MonoidAlgebra.coeff_add, ha, hb])

omit [Fintype V] [DecidableEq V] in
lemma pathMatrix_neg {src dst : E → V} {v : I → V} {w : J → V}
    {A : Matrix I J (WordAlgebra E)} (hA : PathMatrix src dst v w A) :
    PathMatrix src dst v w (-A) := by
  intro i j u hu
  apply hA i j u
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact Finsupp.mem_support_iff.mp hu (by simp [MonoidAlgebra.coeff_neg, hz])

omit [Fintype V] [DecidableEq V] in
lemma pathMatrix_one [DecidableEq I] (src dst : E → V) (v : I → V) :
    PathMatrix src dst v v (1 : Matrix I I (WordAlgebra E)) := by
  classical
  intro i j u hu
  by_cases h : i = j
  · subst j
    have hu' : u ∈ (1 : WordAlgebra E).coeff.support := by simpa using hu
    by_cases h1 : u = 1
    · subst u
      exact rfl
    · have he : (1 : WordAlgebra E) = MonoidAlgebra.single 1 1 := rfl
      rw [he, MonoidAlgebra.coeff_single, Finsupp.support_single] at hu'
      · exact (h1 (Finset.mem_singleton.mp hu')).elim
      · exact one_ne_zero
  · simp [h] at hu

lemma compress_expand_eq (src dst : E → V) {v : I → V} {w : J → V}
    {A : Matrix I J (WordAlgebra E)} (hA : PathMatrix src dst v w A) :
    compress v w (expand (pathSubst src dst) A) = A := by
  apply Matrix.ext
  intro i j
  exact pathSubst_eq_self src dst (hA i j)

lemma pathMatrix_compress_expand (src dst : E → V) (v : I → V) (w : J → V)
    (A : Matrix I J (WordAlgebra E)) :
    PathMatrix src dst v w (compress v w (expand (pathSubst src dst) A)) :=
  fun i j => pathSubst_supported src dst (A i j) (v i) (w j)

lemma expand_selected_column (src dst : E → V) {v : I → V} {w : J → V}
    {A : Matrix I J (WordAlgebra E)} (hA : PathMatrix src dst v w A)
    (i : I) (q : V) (j : J) (hq : q ≠ v i) :
    expand (pathSubst src dst) A (i, q) (j, w j) = 0 := by
  change pathSubst src dst (A i j) q (w j) = 0
  apply pathSubst_zero_of_endpoints src dst (hA i j) (.inl hq)
  by_cases h : q = w j
  · apply Or.inl
    by_contra hc
    have he : v i = w j := hA i j 1 (Finsupp.mem_support_iff.2 hc)
    exact hq (h.trans he.symm)
  · exact .inr h

lemma expand_selected_row (src dst : E → V) {v : I → V} {w : J → V}
    {A : Matrix I J (WordAlgebra E)} (hA : PathMatrix src dst v w A)
    (i : I) (j : J) (q : V) (hq : q ≠ w j) :
    expand (pathSubst src dst) A (i, v i) (j, q) = 0 := by
  change pathSubst src dst (A i j) (v i) q = 0
  apply pathSubst_zero_of_endpoints src dst (hA i j) (.inr hq)
  by_cases h : v i = q
  · apply Or.inl
    by_contra hc
    have he : v i = w j := hA i j 1 (Finsupp.mem_support_iff.2 hc)
    exact hq (h.symm.trans he)
  · exact .inr h

lemma expand_positive_column (src dst : E → V) {v : I → V} {w : J → V}
    {A : Matrix I J (WordAlgebra E)} (hA : PathMatrix src dst v w A)
    (hzero : ∀ i j, (A i j).coeff 1 = 0)
    (i : I × V) (j : J) (q : V) (hq : q ≠ w j) :
    expand (pathSubst src dst) A i (j, q) = 0 :=
  pathSubst_zero_of_endpoints src dst (hA i.1 j) (.inr hq) (.inl (hzero i.1 j))

omit [Fintype V] [DecidableEq V] in
lemma pathMatrix_mul [Finite V] {L : Type*} [Fintype J] (src dst : E → V) {v : I → V}
    {w : J → V} {u : L → V} {A : Matrix I J (WordAlgebra E)}
    {B : Matrix J L (WordAlgebra E)}
    (hA : PathMatrix src dst v w A) (hB : PathMatrix src dst w u B) :
    PathMatrix src dst v u (A * B) := by
  classical
  let _ := Fintype.ofFinite V
  have h := pathMatrix_compress_expand src dst v u (A * B)
  rw [expand_mul, compress_mul_of_right v w u _ _ (expand_selected_column src dst hB),
    compress_expand_eq src dst hA, compress_expand_eq src dst hB] at h
  exact h

omit [Fintype V] [DecidableEq V] in
lemma pathMatrix_inverse [Finite V] [Fintype I] [DecidableEq I] (src dst : E → V)
    {v : I → V} {A B : Matrix I I (WordAlgebra E)}
    (hA : PathMatrix src dst v v A) (hab : A * B = 1) (hba : B * A = 1) :
    PathMatrix src dst v v B := by
  classical
  let _ := Fintype.ofFinite V
  have hc : A * compress v v (expand (pathSubst src dst) B) = 1 := by
    rw [← compress_expand_eq src dst hA,
      ← compress_mul_of_left v v v _ _ (expand_selected_row src dst hA),
      ← expand_mul, hab, expand_one, compress_one]
  have he : compress v v (expand (pathSubst src dst) B) = B := by
    calc
      _ = (B * A) * compress v v (expand (pathSubst src dst) B) := by rw [hba, one_mul]
      _ = B := by rw [mul_assoc, hc, mul_one]
  rw [← he]
  exact pathMatrix_compress_expand src dst v v B

omit [Fintype V] [DecidableEq V] in
/-- Compress an invertible multiplier which is congruent to the identity
modulo a junction matrix with no constant terms. -/
lemma exists_path_multiplier [Finite V] [Fintype I] [Fintype J] [DecidableEq I]
    (src dst : E → V) {v : I → V} {w : J → V}
    {T : Matrix J I (WordAlgebra E)} {A B : Matrix I J (WordAlgebra E)}
    (hT : PathMatrix src dst w v T) (ht0 : ∀ i j, (T i j).coeff 1 = 0)
    (hA : PathMatrix src dst v w A) (hB : PathMatrix src dst v w B)
    {Y : Matrix I J (WordAlgebra E)} (hu : IsUnit (1 + Y * T))
    (hm : (1 + Y * T) * B = A) :
    ∃ Z : Matrix I J (WordAlgebra E), PathMatrix src dst v w Z ∧
      IsUnit (1 + Z * T) ∧ (1 + Z * T) * B = A := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨compress v w (expand (pathSubst src dst) Y),
    pathMatrix_compress_expand src dst v w Y, ?_⟩
  exact compress_multiplier (pathSubst src dst) v w T Y A B
    (expand_positive_column src dst hT ht0) (expand_selected_column src dst hT)
    (compress_expand_eq src dst hT) (expand_selected_column src dst hB)
    (compress_expand_eq src dst hB) (compress_expand_eq src dst hA) hu hm

end Matrices

end DartLean.R163UGP

end

@[expose] public section

/-! Lift path-supported invertible multipliers to units in a sandwich algebra. -/

namespace DartLean.R163UGP

open Matrix

/-- A unit multiplier gives a correction and its inverse correction for the
multiplication with junction matrix `T`. -/
theorem exists_corrections {E V I J : Type*} [Finite V] [Fintype I] [Fintype J]
    [DecidableEq I] (src dst : E → V) {v : I → V} {w : J → V}
    {T : Matrix J I (WordAlgebra E)} {A B : Matrix I J (WordAlgebra E)}
    (hT : PathMatrix src dst w v T) (ht0 : ∀ i j, (T i j).coeff 1 = 0)
    (hA : PathMatrix src dst v w A) (hB : PathMatrix src dst v w B)
    {Y : Matrix I J (WordAlgebra E)} (hu : IsUnit (1 + Y * T))
    (hm : (1 + Y * T) * B = A) :
    ∃ Z W : Matrix I J (WordAlgebra E),
      PathMatrix src dst v w Z ∧ PathMatrix src dst v w W ∧
      Z + W + Z * T * W = 0 ∧ W + Z + W * T * Z = 0 ∧ B + Z * T * B = A := by
  classical
  obtain ⟨Z, hZ, ⟨U, hU⟩, hZB⟩ := exists_path_multiplier src dst hT ht0 hA hB hu hm
  have hUZ : PathMatrix src dst v v (↑U : Matrix I I (WordAlgebra E)) := by
    rw [hU]
    exact pathMatrix_add (pathMatrix_one src dst v) (pathMatrix_mul src dst hZ hT)
  have hInv : PathMatrix src dst v v (↑(U⁻¹) : Matrix I I (WordAlgebra E)) :=
    pathMatrix_inverse src dst hUZ U.mul_inv U.inv_mul
  let W : Matrix I J (WordAlgebra E) := -((↑(U⁻¹) : Matrix I I (WordAlgebra E)) * Z)
  have hW : PathMatrix src dst v w W :=
    pathMatrix_neg (pathMatrix_mul src dst hInv hZ)
  refine ⟨Z, W, hZ, hW, ?_, ?_, ?_⟩
  · have h : (1 + Z * T) * W = -Z := by
      rw [← hU]
      simp only [W, Matrix.mul_neg, ← Matrix.mul_assoc, U.mul_inv, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.one_mul] at h
    rw [add_assoc, h, add_neg_cancel]
  · have h : (↑(U⁻¹) : Matrix I I (WordAlgebra E)) * (1 + Z * T) = 1 := by
      rw [← hU]
      exact U.inv_mul
    have h' := congrArg (fun M : Matrix I I (WordAlgebra E) => M * Z) h
    rw [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, ← Matrix.mul_assoc (↑(U⁻¹) : Matrix I I (WordAlgebra E)) Z T] at h'
    simp only [W, Matrix.neg_mul]
    rw [add_comm (-((↑(U⁻¹) : Matrix I I (WordAlgebra E)) * Z)) Z, add_assoc, ← neg_add, h', add_neg_cancel]
  · simpa only [Matrix.add_mul, Matrix.one_mul] using hZB

section Ring

variable {R E V I J : Type*} [Ring R] [Finite V] [Fintype I] [Fintype J] [DecidableEq I]

/-- The positive ideal admits a sandwich encoding and every compatible path
matrix represents an element of that ideal. -/
structure SandwichEncoding (K : Ideal R) (src dst : E → V) (v : I → V) (w : J → V)
    (T : Matrix J I (WordAlgebra E)) where
  encode : K →+ Matrix I J (WordAlgebra E)
  injective : Function.Injective encode
  paths : ∀ x, PathMatrix src dst v w (encode x)
  onto : ∀ A, PathMatrix src dst v w A → ∃ x, encode x = A
  mul_encode : ∀ x y : K, encode (x * y) = encode x * T * encode y

/-- Transport the correction and its inverse through the sandwich encoding. -/
theorem SandwichEncoding.unit_mul_of_multiplier
    {K : Ideal R} {src dst : E → V} {v : I → V} {w : J → V}
    {T : Matrix J I (WordAlgebra E)}
    (S : SandwichEncoding K src dst v w T)
    (hT : PathMatrix src dst w v T) (ht0 : ∀ i j, (T i j).coeff 1 = 0)
    (a b : K) {Y : Matrix I J (WordAlgebra E)} (hu : IsUnit (1 + Y * T))
    (hm : (1 + Y * T) * S.encode b = S.encode a) :
    ∃ u : R, IsUnit u ∧ (a : R) = u * (b : R) := by
  obtain ⟨Z, W, hZ, hW, hZW, hWZ, hZB⟩ :=
    exists_corrections src dst hT ht0 (S.paths a) (S.paths b) hu hm
  obtain ⟨z, hz⟩ := S.onto Z hZ
  obtain ⟨w', hw⟩ := S.onto W hW
  have hz0 : z + w' + z * w' = 0 := by
    apply S.injective
    simpa only [map_add, map_zero, S.mul_encode, hz, hw] using hZW
  have hw0 : w' + z + w' * z = 0 := by
    apply S.injective
    simpa only [map_add, map_zero, S.mul_encode, hz, hw] using hWZ
  have hzb : b + z * b = a := by
    apply S.injective
    simpa only [map_add, S.mul_encode, hz] using hZB
  have h₁ : (1 + (z : R)) * (1 + (w' : R)) = 1 := by
    have hh := congrArg (fun x : K => (x : R)) hz0
    change (z : R) + (w' : R) + (z : R) * (w' : R) = 0 at hh
    calc
      _ = 1 + ((z : R) + (w' : R) + (z : R) * (w' : R)) := by
        simp only [add_mul, mul_add, mul_one, one_mul]
        abel
      _ = 1 := by rw [hh, add_zero]
  refine ⟨1 + (z : R), ⟨⟨1 + (z : R), 1 + (w' : R), h₁, ?_⟩, rfl⟩, ?_⟩
  · have hh := congrArg (fun x : K => (x : R)) hw0
    change (w' : R) + (z : R) + (w' : R) * (z : R) = 0 at hh
    calc
      _ = 1 + ((w' : R) + (z : R) + (w' : R) * (z : R)) := by
        simp only [add_mul, mul_add, mul_one, one_mul]
        abel
      _ = 1 := by rw [hh, add_zero]
  · have hh := congrArg (fun x : K => (x : R)) hzb
    change (b : R) + (z : R) * (b : R) = (a : R) at hh
    rw [add_mul, one_mul, hh]

end Ring

end DartLean.R163UGP

end
