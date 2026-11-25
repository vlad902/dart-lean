module

public import DartLean.Slop.Rings.R_133.Basis
public import DartLean.Slop.Matrix.Corner
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Lifting the word-operator columns on marked cylinders -/

namespace DartLean.R_133

open CohnPath

variable (prm : R_133.Param)

open scoped Classical in
/-- Multiplication on a marked path cylinder is given by the scalar
coefficients of the corresponding column in the word representation. -/
theorem mul_marked_path (a : R_133 prm) (q : List prm.X)
    (y : prm.X) (hy : ∀ w, rep prm a * app prm (y :: w) =
      app prm (y :: w) * rep prm a) :
    a * (S prm).pth () (q ++ [y]) =
      (Finsupp.linearCombination prm.K
        (fun p : Unit × List prm.X => (S prm).pth () (p.2 ++ [y])))
        (rep prm a (Finsupp.single ((), q) 1)) := by
  classical
  apply rep_injective prm
  rw [map_mul, rep_pth]
  refine end_ext fun x c => ?_
  obtain ⟨⟨⟩, w⟩ := x
  let V := rep prm a (Finsupp.single ((), q) 1)
  let std : CKSys (End_ prm) (sr prm) (sr prm) := stdCK
  change (rep prm a * std.pth () (q ++ [y])) (Finsupp.single ((), w) c) =
    rep prm (Finsupp.linearCombination prm.K
        (fun p : Unit × List prm.X => (S prm).pth () (p.2 ++ [y])) V)
      (Finsupp.single ((), w) c)
  rw [mul_apply_eq_comp]
  simp only [std, stdCK_pth_single (isPath prm () _), ite_true]
  rw [List.append_assoc]
  change rep prm a (Finsupp.single ((), q ++ y :: w) c) = _
  rw [← app_single prm (y :: w) ((), q) c, ← mul_apply_eq_comp, hy, mul_apply_eq_comp]
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  change c • app prm (y :: w) V = _
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  conv_lhs => arg 2; rw [← Finsupp.sum_single V, map_finsuppSum]
  rw [Finsupp.smul_sum]
  simp only [Finsupp.sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨⟨⟩, p⟩ _
  rw [app_single]
  simp only [map_smul, LinearMap.smul_apply, rep_pth]
  rw [stdCK_pth_single (isPath prm () _)]
  simp [Finsupp.smul_single, mul_comm c]


/-- If a marker is absent from both words, prefix comparison across
marked words ends at the marker in both words. -/
theorem marked_prefix_iff {p q : List prm.X} {y z : prm.X}
    (hyq : y ∉ q) (hzp : z ∉ p) :
    p ++ [y] <+: q ++ [z] ↔ p = q ∧ y = z := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h
    have h' : p ++ (y :: s) = q ++ [z] := by simpa using hs
    rcases List.append_eq_append_iff.mp h' with ⟨t, h₁, h₂⟩ | ⟨t, h₁, h₂⟩
    · subst q
      cases t with
      | nil =>
        exact ⟨by simp, (List.cons.inj h₂).1⟩
      | cons f t =>
        have hf : y = f := by simpa using (List.cons.inj h₂).1
        exact False.elim (hyq (by simp [hf]))
    · cases t with
      | nil =>
        exact ⟨by simpa only [List.append_nil] using h₁, (List.cons.inj h₂).1.symm⟩
      | cons f t =>
        have hf : z = f := by simpa using (List.cons.inj h₂).1
        exact False.elim (hzp (by simp [h₁, hf]))
  · rintro ⟨rfl, rfl⟩
    exact List.prefix_rfl


open scoped Classical in
/-- A marked path coefficient is scalar, and separate markers give zero cross terms. -/
theorem marked_path_coeff (a : R_133 prm) (p q : List prm.X) (y z : prm.X)
    (hz : ∀ w, rep prm a * app prm (z :: w) = app prm (z :: w) * rep prm a)
    (hzp : z ∉ p)
    (hy : ∀ v ∈ (rep prm a (Finsupp.single ((), q) 1)).support, y ∉ v.2) :
    (S prm).pths () (p ++ [y]) * a * (S prm).pth () (q ++ [z]) =
      if y = z then algebraMap prm.K (R_133 prm)
        ((rep prm a) (Finsupp.single ((), q) 1) ((), p)) else 0 := by
  classical
  let V := rep prm a (Finsupp.single ((), q) 1)
  let C := S prm
  rw [mul_assoc, mul_marked_path prm a q z hz, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.mul_sum]
  change (∑ v ∈ V.support, C.pths () (p ++ [y]) * (V v • C.pth () (v.2 ++ [z]))) = _
  have entrywise (v : Unit × List prm.X) (hv : v ∈ V.support) :
      C.pths () (p ++ [y]) * C.pth () (v.2 ++ [z]) =
        if v.2 = p ∧ y = z then 1 else 0 := by
    by_cases hev : v.2 = p ∧ y = z
    · rw [ite_eq_left hev, hev.1, hev.2]
      have hh := C.pths_mul_pth_append (isPath prm () (p ++ [z])) []
      have hend : endp (sr prm) () (p ++ [z]) = () := Subsingleton.elim _ _
      rw [hend] at hh
      simpa [C, S] using hh
    · rw [ite_eq_right hev]
      apply C.pths_mul_pth_eq_zero
      · rw [marked_prefix_iff prm (hy v hv) hzp]
        exact fun h => hev ⟨h.1.symm, h.2⟩
      · rw [marked_prefix_iff prm hzp (hy v hv)]
        exact fun h => hev ⟨h.1, h.2.symm⟩
  by_cases he : y = z
  · rw [ite_eq_left he, Finset.sum_eq_single ((), p)]
    · by_cases hp : ((), p) ∈ V.support
      · rw [mul_smul_comm, entrywise _ hp]
        simp [he, V, Algebra.smul_def]
      · have hp0 : V ((), p) = 0 := Finsupp.notMem_support_iff.mp hp
        simp [hp0, V]
    · rintro ⟨⟨⟩, v⟩ hv hne
      rw [mul_smul_comm, entrywise _ hv, ite_eq_right (fun hp => hne (congrArg (fun w : List prm.X => ((), w)) hp.1)), smul_zero]
    · intro hv
      rw [Finsupp.notMem_support_iff.mp hv, zero_smul, mul_zero]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro v hv
    rw [mul_smul_comm, entrywise _ hv, ite_eq_right (fun h => he h.2), smul_zero]

section Complement

variable {A ι : Type*} [Ring A] [Fintype ι] [DecidableEq ι]

/-- Apply a pair of partial inverses on disjoint cylinders, and leave
the complementary cylinder fixed. -/
theorem extend_split_pair (x y : ι → A)
    (hxy : ∀ i j, y i * x j = if i = j then 1 else 0)
    (k l : A) (hlk : l * k = 1) :
    ∃ K L : A, L * K = 1 ∧
      K * L = 1 - ∑ i, x i * (1 - k * l) * y i := by
  let Q := ∑ i, x i * y i
  let p := 1 - Q
  have hQx (j : ι) : Q * x j = x j := by
    simp only [Q, Finset.sum_mul, mul_assoc, hxy]
    simp
  have hyQ (i : ι) : y i * Q = y i := by
    simp only [Q, Finset.mul_sum, ← mul_assoc, hxy]
    simp
  have hp (a : A) : p * (∑ i, x i * a * y i) = 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h : p * x i = 0 := by simp [p, sub_mul, hQx i]
    rw [← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]
  have hq (a : A) : (∑ i, x i * a * y i) * p = 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    have h : y i * p = 0 := by simp [p, mul_sub, hyQ i]
    rw [mul_assoc, h, mul_zero]
  have hpQ : p * Q = 0 := by simpa [Q] using hp 1
  have hpp : p * p = p := by simp [p, mul_sub, hpQ]
  have hmul (a b : A) : (∑ i, x i * a * y i) * (∑ j, x j * b * y j) =
      ∑ i, x i * (a * b) * y i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_assoc (x i * a), ← mul_assoc (y i), ← mul_assoc (y i), hxy]
      simp [mul_assoc]
    · intro j _ hij
      rw [mul_assoc (x i * a), ← mul_assoc (y i), ← mul_assoc (y i), hxy]
      simp [Ne.symm hij]
    · simp
  refine ⟨p + ∑ i, x i * k * y i, p + ∑ i, x i * l * y i, ?_, ?_⟩
  · rw [add_mul, mul_add p, mul_add, hpp, hp, hq, hmul, hlk]
    simp [p, Q]
  · rw [add_mul, mul_add p, mul_add, hpp, hp, hq, hmul]
    have hsum : (∑ i, x i * (1 - k * l) * y i) = Q - ∑ i, x i * (k * l) * y i := by
      simp [Q, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsum]
    dsimp [p]
    abel


/-- Move finitely many disjoint free summands into one of them using a
second family of mutually orthogonal split injections. -/
theorem pack_split_pairs (x y s t : ι → A)
    (hxy : ∀ i j, y i * x j = if i = j then 1 else 0)
    (hst : ∀ i j, t i * s j = if i = j then 1 else 0)
    (i₀ : ι) :
    ∃ k l : A, l * k = 1 ∧
      1 - k * l = (∑ i, x i * y i) - x i₀ * (∑ i, s i * t i) * y i₀ := by
  let Q := ∑ i, x i * y i
  let p := 1 - Q
  let U := ∑ i, x i₀ * s i * y i
  let V := ∑ i, x i * t i * y i₀
  have hQx (j : ι) : Q * x j = x j := by
    simp only [Q, Finset.sum_mul, mul_assoc, hxy]
    simp
  have hyQ (i : ι) : y i * Q = y i := by
    simp only [Q, Finset.mul_sum, ← mul_assoc, hxy]
    simp
  have hpx (j : ι) : p * x j = 0 := by simp [p, sub_mul, hQx j]
  have hyp (j : ι) : y j * p = 0 := by simp [p, mul_sub, hyQ j]
  have hpQ : p * Q = 0 := by simp [Q, Finset.mul_sum, ← mul_assoc, hpx]
  have hpp : p * p = p := by simp [p, mul_sub, hpQ]
  have hpV : p * V = 0 := by simp [V, Finset.mul_sum, ← mul_assoc, hpx]
  have hpU : p * U = 0 := by simp [U, Finset.mul_sum, ← mul_assoc, hpx]
  have hVp : V * p = 0 := by simp [V, Finset.sum_mul, mul_assoc, hyp]
  have hUp : U * p = 0 := by simp [U, Finset.sum_mul, mul_assoc, hyp]
  have hdiag : y i₀ * x i₀ = 1 := by simpa using hxy i₀ i₀
  have hVU : V * U = Q := by
    dsimp only [V, U, Q]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_assoc (x i * t i), ← mul_assoc (y i₀), ← mul_assoc (y i₀), hdiag, one_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (t i), hst]
      simp
    · intro j _ hij
      rw [mul_assoc (x i * t i), ← mul_assoc (y i₀), ← mul_assoc (y i₀), hdiag, one_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (t i), hst]
      simp [Ne.symm hij]
    · simp
  have hUV : U * V = x i₀ * (∑ i, s i * t i) * y i₀ := by
    dsimp only [U, V]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_assoc (x i₀ * s i), ← mul_assoc (y i), ← mul_assoc (y i), hxy]
      simp [mul_assoc]
    · intro j _ hij
      rw [mul_assoc (x i₀ * s i), ← mul_assoc (y i), ← mul_assoc (y i), hxy]
      simp [Ne.symm hij]
    · simp
  refine ⟨p + U, p + V, ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hpp, hpU, hVp, hVU]
    simp [p]
  · rw [add_mul, mul_add, mul_add, hpp, hpV, hUp, hUV]
    dsimp [p]
    abel

end Complement

end DartLean.R_133

/-! # Finite corners presented by mutually orthogonal split pairs -/

namespace DartLean.R_133

open Matrix

section Frame

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

/-- A finite collection of free summands and their coordinate projections. -/
structure SplitFrame where
  incl : ι → R
  proj : ι → R
  pair : ∀ i j, proj i * incl j = if i = j then 1 else 0

namespace SplitFrame

variable (F : SplitFrame (R := R) (ι := ι))

def idempotent : R := ∑ i, F.incl i * F.proj i

theorem idem_incl (j : ι) : F.idempotent * F.incl j = F.incl j := by
  simp [idempotent, Finset.sum_mul, mul_assoc, F.pair]

theorem proj_idem (i : ι) : F.proj i * F.idempotent = F.proj i := by
  simp [idempotent, Finset.mul_sum, ← mul_assoc, F.pair]

theorem isIdempotent : IsIdempotentElem F.idempotent := by
  change F.idempotent * (∑ i, F.incl i * F.proj i) = F.idempotent
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc F.idempotent, F.idem_incl]
  rfl

def ofMatrix (M : Matrix ι ι R) : R := ∑ i, ∑ j, F.incl i * M i j * F.proj j

def toMatrix (a : R) : Matrix ι ι R := fun i j => F.proj i * a * F.incl j

theorem ofMatrix_idem_left (M : Matrix ι ι R) :
    F.idempotent * F.ofMatrix M = F.ofMatrix M := by
  simp [ofMatrix, Finset.mul_sum, ← mul_assoc, F.idem_incl]

theorem ofMatrix_idem_right (M : Matrix ι ι R) :
    F.ofMatrix M * F.idempotent = F.ofMatrix M := by
  simp [ofMatrix, Finset.sum_mul, mul_assoc, F.proj_idem]

theorem ofMatrix_toMatrix (a : R) : F.ofMatrix (F.toMatrix a) = F.idempotent * a * F.idempotent := by
  simp only [ofMatrix, toMatrix, idempotent, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem toMatrix_ofMatrix (M : Matrix ι ι R) : F.toMatrix (F.ofMatrix M) = M := by
  ext i j
  change F.proj i * (∑ x, ∑ y, F.incl x * M x y * F.proj y) * F.incl j = M i j
  simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, F.pair]
  simp [mul_assoc, F.pair]

theorem toMatrix_mul (a b : R) (ha : a * F.idempotent = a) :
    F.toMatrix (a * b) = F.toMatrix a * F.toMatrix b := by
  ext i j
  rw [Matrix.mul_apply]
  have h (k : ι) :
      F.toMatrix a i k * F.toMatrix b k j =
        F.proj i * a * (F.incl k * F.proj k) * b * F.incl j := by
    simp [toMatrix, mul_assoc]
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum]
  change F.proj i * (a * b) * F.incl j =
    F.proj i * a * F.idempotent * b * F.incl j
  rw [mul_assoc (F.proj i) a, ha]
  simp [mul_assoc]

/-- The corner cut out by the frame is the full matrix ring on its coordinates. -/
def cornerMatrixEquiv : F.isIdempotent.Corner ≃+* Matrix ι ι R where
  toFun a := F.toMatrix a.val
  invFun M := ⟨F.ofMatrix M, (Subsemigroup.mem_corner_iff F.isIdempotent).mpr
    ⟨F.ofMatrix_idem_left M, F.ofMatrix_idem_right M⟩⟩
  left_inv a := Subtype.ext (by
    change F.ofMatrix (F.toMatrix a.val) = a.val
    rw [F.ofMatrix_toMatrix, Corner.mul_val F.isIdempotent a,
      Corner.val_mul F.isIdempotent a])
  right_inv := F.toMatrix_ofMatrix
  map_mul' a b := F.toMatrix_mul a.val b.val (Corner.val_mul F.isIdempotent a)
  map_add' a b := by
    ext i j
    change F.proj i * (a.val + b.val) * F.incl j =
      F.proj i * a.val * F.incl j + F.proj i * b.val * F.incl j
    rw [mul_add, add_mul]



theorem ofMatrix_mul (A B : Matrix ι ι R) :
    F.ofMatrix (A * B) = F.ofMatrix A * F.ofMatrix B :=
  congrArg Subtype.val (map_mul F.cornerMatrixEquiv.symm A B)

theorem ofMatrix_add (A B : Matrix ι ι R) :
    F.ofMatrix (A + B) = F.ofMatrix A + F.ofMatrix B :=
  congrArg Subtype.val (map_add F.cornerMatrixEquiv.symm A B)

theorem ofMatrix_sub (A B : Matrix ι ι R) :
    F.ofMatrix (A - B) = F.ofMatrix A - F.ofMatrix B :=
  congrArg Subtype.val (map_sub F.cornerMatrixEquiv.symm A B)

theorem ofMatrix_zero : F.ofMatrix 0 = 0 :=
  congrArg Subtype.val (map_zero F.cornerMatrixEquiv.symm)

theorem ofMatrix_one : F.ofMatrix 1 = F.idempotent :=
  congrArg Subtype.val (map_one F.cornerMatrixEquiv.symm)

section Scalar

variable {K V : Type*} [Field K] [Algebra K R] [AddCommGroup V] [Module K V]
variable (basis : Module.Basis ι K V)

/-- An endomorphism over the coefficient field acting in the given corner. -/
noncomputable def scalarEnd : Module.End K V →+* F.isIdempotent.Corner :=
  F.cornerMatrixEquiv.symm.toRingHom.comp
    ((algebraMap K R).mapMatrix.comp (LinearMap.toMatrixAlgEquiv basis).toRingHom)

/-- A field-valued column expressed using the ring inclusions. -/
noncomputable def column (v : V) : R := ∑ i, basis.repr v i • F.incl i

/-- A field-valued row expressed using the ring projections. -/
noncomputable def row (w : V →ₗ[K] K) : R := ∑ i, w (basis i) • F.proj i

theorem proj_column (v : V) (i : ι) : F.proj i * F.column basis v =
    algebraMap K R (basis.repr v i) := by
  simp only [column, Finset.mul_sum, mul_smul_comm, F.pair]
  simp [Algebra.smul_def]

theorem row_incl (w : V →ₗ[K] K) (i : ι) : F.row basis w * F.incl i =
    algebraMap K R (w (basis i)) := by
  simp only [row, Finset.sum_mul, smul_mul_assoc, F.pair]
  simp [Algebra.smul_def]

theorem column_support (v : V) : F.idempotent * F.column basis v = F.column basis v := by
  simp only [column, Finset.mul_sum, mul_smul_comm, F.idem_incl]

theorem row_support (w : V →ₗ[K] K) : F.row basis w * F.idempotent = F.row basis w := by
  simp only [row, Finset.sum_mul, smul_mul_assoc, F.proj_idem]

theorem row_mul_column (w : V →ₗ[K] K) (v : V) : F.row basis w * F.column basis v =
    algebraMap K R (w v) := by
  rw [show w v = ∑ i, basis.repr v i * w (basis i) from by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      (congrArg w (basis.sum_repr v)).symm]
  simp only [column, Finset.mul_sum, map_sum, mul_smul_comm, row_incl]
  simp [Algebra.smul_def, map_mul]

theorem proj_scalarEnd_incl (A : Module.End K V) (i j : ι) :
    F.proj i * (F.scalarEnd basis A).val * F.incl j =
      algebraMap K R (basis.repr (A (basis j)) i) := by
  have h := congrFun (congrFun (F.toMatrix_ofMatrix
    (((LinearMap.toMatrixAlgEquiv basis) A).map (algebraMap K R))) i) j
  change F.proj i * F.ofMatrix (((LinearMap.toMatrixAlgEquiv basis) A).map (algebraMap K R)) *
    F.incl j = _
  simpa [toMatrix, LinearMap.toMatrixAlgEquiv_apply] using h

theorem scalarEnd_mul_column (A : Module.End K V) (v : V) :
    (F.scalarEnd basis A).val * F.column basis v = F.column basis (A v) := by
  have hleft : F.idempotent * ((F.scalarEnd basis A).val * F.column basis v) =
      (F.scalarEnd basis A).val * F.column basis v := by
    rw [← mul_assoc, Corner.mul_val F.isIdempotent]
  have hreconstruct (x : R) (hx : F.idempotent * x = x) :
      (∑ i, F.incl i * (F.proj i * x)) = x := by
    simpa [idempotent, Finset.sum_mul, mul_assoc] using hx
  conv_lhs => rw [← hreconstruct _ hleft]
  conv_rhs => rw [← hreconstruct _ (F.column_support basis (A v))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [F.proj_column]
  rw [show basis.repr (A v) i = ∑ j, basis.repr v j * basis.repr (A (basis j)) i from by
    simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      using (congrArg (fun x => basis.repr (A x) i) (basis.sum_repr v)).symm]
  rw [column, Finset.mul_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, F.proj_scalarEnd_incl, Algebra.smul_def, map_mul]

theorem row_mul_scalarEnd (w : V →ₗ[K] K) (A : Module.End K V) :
    F.row basis w * (F.scalarEnd basis A).val = F.row basis (w.comp A) := by
  have hright : (F.row basis w * (F.scalarEnd basis A).val) * F.idempotent =
      F.row basis w * (F.scalarEnd basis A).val := by
    rw [mul_assoc, Corner.val_mul F.isIdempotent]
  have hreconstruct (x : R) (hx : x * F.idempotent = x) :
      (∑ j, (x * F.incl j) * F.proj j) = x := by
    simpa [idempotent, Finset.mul_sum, mul_assoc] using hx
  conv_lhs => rw [← hreconstruct _ hright]
  conv_rhs => rw [← hreconstruct _ (F.row_support basis _)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [F.row_incl, LinearMap.comp_apply]
  rw [show w (A (basis j)) = ∑ i, basis.repr (A (basis j)) i * w (basis i) from by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      (congrArg w (basis.sum_repr (A (basis j)))).symm]
  rw [row, Finset.sum_mul, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, smul_mul_assoc, F.proj_scalarEnd_incl, Algebra.smul_def, ← map_mul, mul_comm]

theorem column_mul_row (v : V) (w : V →ₗ[K] K) :
    F.column basis v * F.row basis w = (F.scalarEnd basis (w.smulRight v)).val := by
  have hls : F.idempotent * (F.column basis v * F.row basis w) =
      F.column basis v * F.row basis w := by rw [← mul_assoc, F.column_support]
  have hrs : (F.column basis v * F.row basis w) * F.idempotent =
      F.column basis v * F.row basis w := by rw [mul_assoc, F.row_support]
  have h := congrArg F.ofMatrix (show F.toMatrix (F.column basis v * F.row basis w) =
      F.toMatrix (F.scalarEnd basis (w.smulRight v)).val from by
    ext i j
    change F.proj i * (F.column basis v * F.row basis w) * F.incl j =
      F.proj i * (F.scalarEnd basis (w.smulRight v)).val * F.incl j
    rw [← mul_assoc (F.proj i), mul_assoc (F.proj i * F.column basis v), F.proj_column,
      F.row_incl, F.proj_scalarEnd_incl, ← map_mul]
    simp [mul_comm])
  rwa [F.ofMatrix_toMatrix, F.ofMatrix_toMatrix, hls, hrs,
    Corner.mul_val F.isIdempotent, Corner.val_mul F.isIdempotent] at h

theorem scalarEnd_squared_compression (a : R) {H J : Module.End K V}
    (hH : F.idempotent * a * F.idempotent = (F.scalarEnd basis H).val)
    (hJ : F.idempotent * (a * a) * F.idempotent = (F.scalarEnd basis J).val)
    (u : V) (w : V →ₗ[K] K) :
    F.row basis w * a * (1 - F.idempotent) * a * F.column basis u =
      algebraMap K R (w ((J - H ^ 2) u)) := by
  have hcol := F.column_support basis u
  have hrow := F.row_support basis w
  have h₁ : F.row basis w * a * a * F.column basis u =
      F.row basis w * (F.scalarEnd basis J).val * F.column basis u := by
    rw [← hJ]
    calc
      _ = (F.row basis w * F.idempotent) * (a * a) *
          (F.idempotent * F.column basis u) := by rw [hrow, hcol]; noncomm_ring
      _ = _ := by noncomm_ring
  have h₂ : F.row basis w * a * F.idempotent * a * F.column basis u =
      F.row basis w * (F.scalarEnd basis H).val * (F.scalarEnd basis H).val * F.column basis u := by
    rw [← hH]
    calc
      _ = (F.row basis w * F.idempotent) * a * (F.idempotent * F.idempotent) *
          a * (F.idempotent * F.column basis u) := by rw [hrow, hcol, F.isIdempotent.eq]
      _ = _ := by noncomm_ring
  rw [mul_sub, mul_one, sub_mul, sub_mul, h₁, h₂, F.row_mul_scalarEnd, F.row_mul_scalarEnd,
    F.row_mul_scalarEnd, F.row_mul_column, F.row_mul_column, ← map_sub]
  simp [sq, mul_apply_eq_comp]


/-- The same scalar matrix acting on a repeated coefficient corner. -/
noncomputable def scalarPart (z : R) (A : Module.End K V) : R :=
  F.ofMatrix (((LinearMap.toMatrixAlgEquiv basis) A).map (fun c => c • z))

theorem scalarPart_sub (z : R) (A B : Module.End K V) :
    F.scalarPart basis z (A - B) = F.scalarPart basis z A - F.scalarPart basis z B := by
  simp only [scalarPart, map_sub, ← F.ofMatrix_sub]
  congr
  ext i j
  simp [sub_smul]

theorem scalarPart_mul (z z' : R) (A B : Module.End K V) :
    F.scalarPart basis z A * F.scalarPart basis z' B =
      F.scalarPart basis (z * z') (A * B) := by
  rw [scalarPart, scalarPart, ← F.ofMatrix_mul, scalarPart, map_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Matrix.map_apply, Matrix.mul_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.map_apply, Matrix.map_apply, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem scalarPart_zero_coeff (A : Module.End K V) : F.scalarPart basis (0 : R) A = 0 := by
  rw [scalarPart]
  conv_rhs => rw [← F.ofMatrix_zero]
  congr 1
  ext
  simp

theorem scalarPart_one (z : R) : F.scalarPart basis z (1 : Module.End K V) =
    ∑ i, F.incl i * z * F.proj i := by
  rw [scalarPart, map_one]
  simp [ofMatrix, Matrix.one_apply, ite_smul]

theorem scalarPart_eq_scalarEnd (A : Module.End K V) :
    F.scalarPart basis 1 A = (F.scalarEnd basis A).val := by
  change F.ofMatrix (((LinearMap.toMatrixAlgEquiv basis) A).map (fun c => c • (1 : R))) =
    F.ofMatrix (((LinearMap.toMatrixAlgEquiv basis) A).map (algebraMap K R))
  congr 1
  ext
  simp [Algebra.smul_def]

theorem scalarPart_supported_total (z : R) (A : Module.End K V) :
    F.idempotent * F.scalarPart basis z A = F.scalarPart basis z A ∧
    F.scalarPart basis z A * F.idempotent = F.scalarPart basis z A :=
  ⟨F.ofMatrix_idem_left _, F.ofMatrix_idem_right _⟩

end Scalar

end SplitFrame

end Frame

end DartLean.R_133

/-! # Peirce Schur elimination with explicit relative inverses -/

namespace DartLean.R_133

section Peirce

variable {R : Type*} [Ring R]

/-- An element carried by the corner with identity `p`. -/
def Supported (p x : R) : Prop := p * x = x ∧ x * p = x

namespace Supported

theorem add {p x y : R} (hx : Supported p x) (hy : Supported p y) :
    Supported p (x + y) := ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩

theorem mul {p x y : R} (hx : Supported p x) (hy : Supported p y) :
    Supported p (x * y) := ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩

end Supported

/-- An invertible element in a specified corner, including its support. -/
def UnitIn (p x : R) : Prop :=
  Supported p x ∧ ∃ y, Supported p y ∧ x * y = p ∧ y * x = p

/-- A clean decomposition of an element in a specified corner. -/
def CleanIn (p a : R) : Prop :=
  ∃ e, IsIdempotentElem e ∧ Supported p e ∧ UnitIn p (a - e)

namespace UnitIn

theorem mul {p x y : R} (hx : UnitIn p x) (hy : UnitIn p y) : UnitIn p (x * y) := by
  obtain ⟨hxs, x', hxs', hxx', hx'x⟩ := hx
  obtain ⟨hys, y', hys', hyy', hy'y⟩ := hy
  refine ⟨hxs.mul hys, y' * x', hys'.mul hxs', ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc y, hyy', hxs'.1, hxx']
  · rw [mul_assoc, ← mul_assoc x', hx'x, hys.1, hy'y]

theorem add_sqZero {p z : R} (hp : IsIdempotentElem p)
    (hz : Supported p z) (hzz : z * z = 0) : UnitIn p (p + z) := by
  have h : Supported p (p - z) := by
    constructor
    · rw [mul_sub, hp.eq, hz.1]
    · rw [sub_mul, hp.eq, hz.2]
  refine ⟨(show Supported p p from ⟨hp.eq, hp.eq⟩).add hz, p - z, h, ?_, ?_⟩
  · rw [add_mul, mul_sub, mul_sub, hp.eq, hz.1, hz.2, hzz, sub_zero, sub_add_cancel]
  · rw [sub_mul, mul_add, mul_add, hp.eq, hz.1, hz.2, hzz, add_zero, add_sub_cancel_right]

theorem ofRingHomCorner {p x : R} (hp : IsIdempotentElem p)
    (w : hp.Corner) (hw : w.val = x) (hu : IsUnit w) : UnitIn p x := by
  obtain ⟨U, rfl⟩ := hu
  subst x
  refine ⟨⟨Corner.mul_val hp _, Corner.val_mul hp _⟩, (↑U⁻¹ : hp.Corner).val,
    ⟨Corner.mul_val hp _, Corner.val_mul hp _⟩, ?_, ?_⟩
  · exact congrArg Subtype.val U.mul_inv
  · exact congrArg Subtype.val U.inv_mul

end UnitIn

theorem cleanIn_ofCorner {p : R} (hp : IsIdempotentElem p)
    (a : hp.Corner) (h : ∃ e u : hp.Corner, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u) :
    CleanIn p a.val := by
  obtain ⟨e, u, he, hu, hsum⟩ := h
  refine ⟨e.val, congrArg Subtype.val he, ⟨Corner.mul_val hp _, Corner.val_mul hp _⟩,
    UnitIn.ofRingHomCorner hp u ?_ hu⟩
  have hh := congrArg Subtype.val hsum
  change a.val = e.val + u.val at hh
  rw [hh, add_comm, add_sub_cancel_right]

/-- Eliminate a cleanly corrected pivot in a corner whose identity is (p+q). -/
theorem cleanIn_ofSchur (a p q f d g : R)
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : p * q = 0) (hqp : q * p = 0)
    (hf : IsIdempotentElem f) (hfs : Supported q f)
    (hd : d = q * a * q - f) (hds : Supported q d)
    (hgs : Supported q g) (hdg : d * g = q) (hgd : g * d = q)
    (hclean : CleanIn p (p * a * p - p * a * g * a * p)) :
    CleanIn (p + q) ((p + q) * a * (p + q)) := by
  obtain ⟨e, he, hes, hu, v, hv, huv, hvu⟩ := hclean
  let u := p * a * p - p * a * g * a * p - e
  change Supported p u at hu
  let r := p + q
  have hr : IsIdempotentElem r := by
    change (p + q) * (p + q) = p + q
    rw [add_mul, mul_add p, mul_add q, hp.eq, hq.eq, hpq, hqp, add_zero, zero_add]
  have hpSupp (x : R) (hs : Supported p x) : Supported r x := by
    have h₁ : q * x = 0 := by rw [← hs.1, ← mul_assoc, hqp, zero_mul]
    have h₂ : x * q = 0 := by rw [← hs.2, mul_assoc, hpq, mul_zero]
    constructor
    · dsimp [r]; rw [add_mul, hs.1, h₁, add_zero]
    · dsimp [r]; rw [mul_add, hs.2, h₂, add_zero]
  have hqSupp (x : R) (hs : Supported q x) : Supported r x := by
    have h₁ : p * x = 0 := by rw [← hs.1, ← mul_assoc, hpq, zero_mul]
    have h₂ : x * p = 0 := by rw [← hs.2, mul_assoc, hqp, mul_zero]
    constructor
    · dsimp [r]; rw [add_mul, h₁, hs.1, zero_add]
    · dsimp [r]; rw [mul_add, h₂, hs.2, zero_add]
  have cross₁ (x y : R) (hx : Supported p x) (hy : Supported q y) : x * y = 0 := by
    rw [← hx.2, ← hy.1, mul_assoc x, ← mul_assoc p, hpq, zero_mul, mul_zero]
  have cross₂ (x y : R) (hx : Supported q x) (hy : Supported p y) : x * y = 0 := by
    rw [← hx.2, ← hy.1, mul_assoc x, ← mul_assoc q, hqp, zero_mul, mul_zero]
  have hmid : UnitIn r (u + d) := by
    refine ⟨(hpSupp u hu).add (hqSupp d hds), v + g, (hpSupp v hv).add (hqSupp g hgs), ?_, ?_⟩
    · rw [add_mul, mul_add u, mul_add d, huv, hdg, cross₁ u g hu hgs, cross₂ d v hds hv,
        add_zero, zero_add]
    · rw [add_mul, mul_add v, mul_add g, hvu, hgd, cross₁ v d hv hds, cross₂ g u hgs hu,
        add_zero, zero_add]
  let b := p * a * g
  let c := g * a * p
  have hgp : g * p = 0 := by rw [← hgs.2, mul_assoc, hqp, mul_zero]
  have hpg : p * g = 0 := by rw [← hgs.1, ← mul_assoc, hpq, zero_mul]
  have hbs : Supported r b := by
    constructor
    · dsimp [r, b]; rw [add_mul, ← mul_assoc p, ← mul_assoc q,
        ← mul_assoc p p, ← mul_assoc q p, hp.eq, hqp, zero_mul, zero_mul, add_zero]
    · dsimp [r, b]; rw [mul_assoc (p * a), mul_add g, hgp, hgs.2, zero_add]
  have hcs : Supported r c := by
    constructor
    · dsimp [r, c]; rw [← mul_assoc, ← mul_assoc, add_mul, hpg, hgs.1, zero_add]
    · dsimp [r, c]; rw [mul_assoc (g * a), mul_add p, hp.eq, hpq, add_zero]
  have hbb : b * b = 0 := by
    change (p * a * g) * (p * a * g) = 0
    rw [mul_assoc (p*a), ← mul_assoc g, ← mul_assoc g, hgp, zero_mul, zero_mul, mul_zero]
  have hcc : c * c = 0 := by
    change (g * a * p) * (g * a * p) = 0
    rw [mul_assoc (g*a), ← mul_assoc p, ← mul_assoc p, hpg, zero_mul, zero_mul, mul_zero]
  have hbu : b * u = 0 := by rw [← hu.1, ← mul_assoc, show b * p = 0 by simp [b, mul_assoc, hgp], zero_mul]
  have huc : u * c = 0 := by
    rw [← hu.2, mul_assoc, show p * c = 0 by simp [c, ← mul_assoc, hpg], mul_zero]
  have hbd : b * d = p * a * q := by simp [b, mul_assoc, hgd]
  have hdc : d * c = q * a * p := by simp [c, ← mul_assoc, hdg]
  have hfac : (r + b) * (u + d) * (r + c) = r * a * r - (e + f) := by
    rw [add_mul, (hpSupp u hu).add (hqSupp d hds) |>.1, mul_add b, hbu, hbd, zero_add]
    rw [mul_add, add_mul, add_mul, (hpSupp u hu).2, (hqSupp d hds).2,
      add_mul (u + d), add_mul u, huc, hdc, zero_add]
    have hba : p * a * q * r = p * a * q := by
      dsimp [r]; rw [mul_assoc, mul_add q, hqp, hq.eq, zero_add]
    have hbc : p * a * q * c = p * a * g * a * p := by
      dsimp [c]; rw [mul_assoc (p * a), ← mul_assoc q, ← mul_assoc q, hgs.1]
      noncomm_ring
    rw [hba, hbc, hd]
    dsimp [u, r]
    noncomm_ring
  refine ⟨e + f, ?_, (hpSupp e hes).add (hqSupp f hfs), ?_⟩
  · change (e + f) * (e + f) = e + f
    rw [add_mul, mul_add e, mul_add f, he.eq, hf.eq, cross₁ e f hes hfs, cross₂ f e hfs hes,
      add_zero, zero_add]
  · rw [← hfac]
    exact ((UnitIn.add_sqZero hr hbs hbb).mul hmid).mul (UnitIn.add_sqZero hr hcs hcc)

end Peirce

end DartLean.R_133
