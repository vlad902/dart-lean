module

public import DartLean.Slop.Regular.IdempotentCancellation


@[expose] public section

namespace DartLean

open Matrix

/-!
# Unit regularity passes to matrix rings

**Goodearl, *Von Neumann Regular Rings*, 2nd ed., Corollary 4.7**: if `R` is unit regular then so
is `Mₙ(R)`.  This file assembles the element-wise cancellation theory of
`DartLean/Slop/Regular/IdempotentCancellation.lean` into that statement, and is the whole content of
`MP_2_P_13`.

## The argument

Write `T = Mₙ(R)` and work inside `S = M₃(T)` (three blocks are exactly what the bookkeeping
below needs).  Matrix units `Matrix.single k l a` with block entries `a : T` make every step a
one-line `single * single` computation.

1. **`Rⁿ` cancels** (Goodearl 4.5).  The block identity `ζ = single 0 0 (1 : T)` is the sum of the
   `n` rank-one idempotents `single 0 0 (Matrix.single i i 1)`, whose corners in `S` are copies of
   `R`; `R` is unit regular, hence has stable range one, so each of them cancels
   (`hasCancel1_of_cornerSR1`), and orthogonal sums of cancelling idempotents cancel
   (`HasCancel1.add`).  A `Finset` induction over the diagonal gives `HasCancel1 ζ`.
2. **Internal cancellation for `T`** (Goodearl 4.1(b)).  Given idempotents `e ≅ f` in `T`,
   splitting `ζ` two ways and transporting along `e ≅ f` produces
   `ζ ⊕ (1-e) ≅ ζ ⊕ (1-f)` inside `S`; cancelling `ζ` and descending from the block back to `T`
   gives `1 - e ≅ 1 - f`.
3. **Unit regularity** (Goodearl 4.1, `(d) ⟹ (a)`): `isUnitRegular_of_idemEquiv_compl` needs only
   that and von Neumann regularity of `T`, which `MP_2_P_14` supplies.
-/

universe u v

/-! ## Matrix-unit bookkeeping -/

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Type v} [Ring T]

theorem single_mul_single_eq (k l m : ι) (a b : T) :
    (Matrix.single k l a : Matrix ι ι T) * Matrix.single l m b = Matrix.single k m (a * b) := by
  rw [Matrix.single_mul_single_same]

theorem single_mul_single_eq_zero {k l l' m : ι} (h : l ≠ l') (a b : T) :
    (Matrix.single k l a : Matrix ι ι T) * Matrix.single l' m b = 0 := by
  simp [Matrix.single_mul_single_of_ne, h]

theorem isIdempotentElem_single {k : ι} {a : T} (ha : IsIdempotentElem a) :
    IsIdempotentElem (Matrix.single k k a : Matrix ι ι T) := by
  change Matrix.single k k a * Matrix.single k k a = Matrix.single k k a
  rw [single_mul_single_eq, ha.eq]

/-- The block embedding `T → Mᵢ(T)` at slot `k` preserves Murray–von Neumann equivalence. -/
theorem idemEquiv_single {k : ι} {a b : T} (h : DartLean.IsoIdemElem a b) :
    DartLean.IsoIdemElem (Matrix.single k k a : Matrix ι ι T) (Matrix.single k k b) := by
  obtain ⟨x, y, hxy, hyx⟩ := h
  exact ⟨Matrix.single k k x, Matrix.single k k y,
    by rw [single_mul_single_eq, hxy], by rw [single_mul_single_eq, hyx]⟩

/-- ...and reflects it: the block embedding is injective onto the corner `single k k 1 · S ·
single k k 1`, so witnesses may be normalized into that corner and read off. -/
theorem idemEquiv_of_single {k : ι} {a b : T} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : DartLean.IsoIdemElem (Matrix.single k k a : Matrix ι ι T) (Matrix.single k k b)) : DartLean.IsoIdemElem a b := by
  obtain ⟨X, Y, h1, h2, h3, h4, hXY, hYX⟩ :=
    DartLean.IsoIdemElem.exists_corner (isIdempotentElem_single ha) (isIdempotentElem_single hb) h
  have hX : Matrix.single k k (a * X k k * b) = X := by
    rw [← Matrix.single_mul_mul_single, h1, h2]
  have hY : Matrix.single k k (b * Y k k * a) = Y := by
    rw [← Matrix.single_mul_mul_single, h3, h4]
  refine ⟨a * X k k * b, b * Y k k * a, ?_, ?_⟩
  · have h' : Matrix.single k k ((a * X k k * b) * (b * Y k k * a)) = Matrix.single k k a := by
      rw [← single_mul_single_eq, hX, hY]; exact hXY
    have := congrArg (fun M : Matrix ι ι T => M k k) h'
    simpa using this
  · have h' : Matrix.single k k ((b * Y k k * a) * (a * X k k * b)) = Matrix.single k k b := by
      rw [← single_mul_single_eq, hX, hY]; exact hYX
    have := congrArg (fun M : Matrix ι ι T => M k k) h'
    simpa using this

/-- Moving a summand between two diagonal slots. -/
theorem idemEquiv_single_slot {k l : ι} {a : T} (ha : IsIdempotentElem a) :
    DartLean.IsoIdemElem (Matrix.single k k a : Matrix ι ι T) (Matrix.single l l a) :=
  ⟨Matrix.single k l a, Matrix.single l k a,
    by rw [single_mul_single_eq, ha.eq], by rw [single_mul_single_eq, ha.eq]⟩

/-- **Splitting a free block.** `1 = e + (1 - e)` realized as an equivalence between the block
identity at slot `k` and `e` at slot `k` plus `1 - e` at slot `l`. -/
theorem idemEquiv_single_one_split {k l : ι} (hkl : k ≠ l) {e : T} (he : IsIdempotentElem e) :
    DartLean.IsoIdemElem (Matrix.single k k (1 : T) : Matrix ι ι T)
      (Matrix.single k k e + Matrix.single l l (1 - e)) := by
  have he' : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have he'' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have he₁ : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
  refine ⟨Matrix.single k k e + Matrix.single k l (1 - e),
          Matrix.single k k e + Matrix.single l k (1 - e), ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, single_mul_single_eq,
      single_mul_single_eq_zero hkl, single_mul_single_eq_zero hkl.symm,
      single_mul_single_eq, he.eq, he₁, add_zero, zero_add, ← Matrix.single_add]
    congr 1
    abel
  · rw [add_mul, mul_add, mul_add, single_mul_single_eq, single_mul_single_eq,
      single_mul_single_eq, single_mul_single_eq, he.eq, he', he'', he₁]
    simp

end Blocks

/-! ## `Rⁿ` cancels -/

section Cancel

variable {R : Type u} [Ring R]

/-- The `0/1` diagonal idempotent supported on a finite set of indices. -/
private def diagIdem {n : ℕ} (t : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun j => if j ∈ t then (1 : R) else 0)

private theorem diagIdem_idem {n : ℕ} (t : Finset (Fin n)) :
    IsIdempotentElem (diagIdem t : Matrix (Fin n) (Fin n) R) := by
  change diagIdem t * diagIdem t = diagIdem t
  rw [diagIdem, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j ∈ t <;> simp [h]

private theorem diagIdem_empty {n : ℕ} : (diagIdem (∅ : Finset (Fin n)) : Matrix (Fin n) (Fin n) R)
    = 0 := by
  rw [diagIdem]
  simp

private theorem diagIdem_univ {n : ℕ} :
    (diagIdem (Finset.univ : Finset (Fin n)) : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [diagIdem]
  simp

private theorem diagIdem_insert {n : ℕ} {a : Fin n} {t : Finset (Fin n)} (ha : a ∉ t) :
    (diagIdem (insert a t) : Matrix (Fin n) (Fin n) R)
      = Matrix.single a a 1 + diagIdem t := by
  rw [diagIdem, diagIdem, ← Matrix.diagonal_single, Matrix.diagonal_add]
  congr 1
  funext j
  by_cases hja : j = a
  · subst hja
    simp [ha]
  · simp [Finset.mem_insert, hja]

private theorem diagIdem_orth {n : ℕ} {a : Fin n} {t : Finset (Fin n)} (ha : a ∉ t) :
    (Matrix.single a a (1 : R)) * (diagIdem t : Matrix (Fin n) (Fin n) R) = 0 ∧
      (diagIdem t : Matrix (Fin n) (Fin n) R) * Matrix.single a a (1 : R) = 0 := by
  constructor <;>
  · rw [diagIdem, ← Matrix.diagonal_single, Matrix.diagonal_mul_diagonal]
    rw [show (0 : Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun _ => (0 : R)) from
      (Matrix.diagonal_zero).symm]
    congr 1
    funext j
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [Ne.symm hja]

/-- Each rank-one matrix unit `single k k (single i i 1)` has a corner isomorphic to `R`, so it
cancels whenever `R` has (right) stable range one. -/
theorem cornerSR1_single_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (hR : IsStableRange1' R) (k : ι) (i : κ) :
    CornerSR1 (Matrix.single k k (Matrix.single i i (1 : R)) :
      Matrix ι ι (Matrix κ κ R)) := by
  refine cornerSR1_of_map hR (fun r => Matrix.single k k (Matrix.single i i r)) ?_ ?_ rfl ?_ ?_
  · intro r r'
    rw [Matrix.single_add, Matrix.single_add]
  · intro r r'
    rw [single_mul_single_eq, single_mul_single_eq]
  · intro r r' hrr
    have h1 := congrArg (fun M : Matrix ι ι (Matrix κ κ R) => M k k) hrr
    simp only [Matrix.single_apply_same] at h1
    have h2 := congrArg (fun M : Matrix κ κ R => M i i) h1
    simpa using h2
  · intro z
    refine ⟨(z k k) i i, ?_⟩
    rw [Matrix.single_mul_mul_single, Matrix.single_mul_mul_single, one_mul, mul_one]

/-- **Goodearl 4.5 for a free block.** The block identity `single k k (1 : Mₙ(R))` cancels. -/
theorem hasCancel1_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hR : IsStableRange1' R) (k : ι) :
    HasCancel1 (Matrix.single k k (1 : Matrix (Fin n) (Fin n) R) :
      Matrix ι ι (Matrix (Fin n) (Fin n) R)) := by
  have key : ∀ t : Finset (Fin n),
      HasCancel1 (Matrix.single k k (diagIdem t : Matrix (Fin n) (Fin n) R) :
        Matrix ι ι (Matrix (Fin n) (Fin n) R)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        rw [diagIdem_empty, Matrix.single_zero]
        exact hasCancel1_zero
    | insert a t ha ih =>
        obtain ⟨horth₁, horth₂⟩ := diagIdem_orth (R := R) ha
        rw [diagIdem_insert ha, Matrix.single_add]
        refine HasCancel1.add (isIdempotentElem_single (isIdempotentElem_single
            (IsIdempotentElem.one))) (isIdempotentElem_single (diagIdem_idem t)) ?_ ?_ ?_ ih
        · rw [single_mul_single_eq, horth₁, Matrix.single_zero]
        · rw [single_mul_single_eq, horth₂, Matrix.single_zero]
        · exact hasCancel1_of_cornerSR1
            (isIdempotentElem_single (isIdempotentElem_single IsIdempotentElem.one))
            (cornerSR1_single_single hR k a)
  have h := key Finset.univ
  rwa [diagIdem_univ] at h

end Cancel

/-! ## Internal cancellation, and unit regularity of `Mₙ(R)` -/

section Main

variable {R : Type u} [Ring R] {n : ℕ}

local notation "Tn" => Matrix (Fin n) (Fin n) R

/-- **Goodearl 4.1(b) for `Mₙ(R)`.** Equivalent idempotents of `Mₙ(R)` have equivalent
complements, provided `R` is unit regular. -/
theorem idemEquiv_one_sub_matrix (hR : IsUnitRegular R)
    {e f : Matrix (Fin n) (Fin n) R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : DartLean.IsoIdemElem e f) : DartLean.IsoIdemElem (1 - e) (1 - f) := by
  have hsr : IsStableRange1' R := isStableRange1'_of_isUnitRegular hR
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  have hf' : IsIdempotentElem (1 - f) := hf.one_sub
  -- the three slots
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hζ : IsIdempotentElem (Matrix.single (0 : Fin 3) 0 (1 : Tn) : Matrix (Fin 3) (Fin 3) Tn) :=
    isIdempotentElem_single IsIdempotentElem.one
  have hse : IsIdempotentElem (Matrix.single (0 : Fin 3) 0 e : Matrix (Fin 3) (Fin 3) Tn) :=
    isIdempotentElem_single he
  have hsf : IsIdempotentElem (Matrix.single (0 : Fin 3) 0 f : Matrix (Fin 3) (Fin 3) Tn) :=
    isIdempotentElem_single hf
  have hse2 : IsIdempotentElem
      (Matrix.single (2 : Fin 3) 2 (1 - e) : Matrix (Fin 3) (Fin 3) Tn) :=
    isIdempotentElem_single he'
  have hsf1 : IsIdempotentElem
      (Matrix.single (1 : Fin 3) 1 (1 - f) : Matrix (Fin 3) (Fin 3) Tn) :=
    isIdempotentElem_single hf'
  have hsf2 : IsIdempotentElem
      (Matrix.single (2 : Fin 3) 2 (1 - f) : Matrix (Fin 3) (Fin 3) Tn) :=
    isIdempotentElem_single hf'
  -- the two splittings of the block identity
  have hA := idemEquiv_single_one_split (T := Tn) h02 he
  have hB := idemEquiv_single_one_split (T := Tn) h01 hf
  -- transport `e ≅ f` into slot 0
  have hC : DartLean.IsoIdemElem (Matrix.single (0 : Fin 3) 0 e : Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (0 : Fin 3) 0 f) := idemEquiv_single hef
  have hD : DartLean.IsoIdemElem
      (Matrix.single (0 : Fin 3) 0 e + Matrix.single (2 : Fin 3) 2 (1 - e) :
        Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (0 : Fin 3) 0 f + Matrix.single (2 : Fin 3) 2 (1 - e)) :=
    DartLean.IsoIdemElem.add hse hse2 hsf hse2 (DartLean.single_mul_single_eq_zero h02 _ _) (DartLean.single_mul_single_eq_zero h02.symm _ _)
      (DartLean.single_mul_single_eq_zero h02 _ _) (DartLean.single_mul_single_eq_zero h02.symm _ _) hC (DartLean.IsoIdemElem.refl hse2)
  have hII : DartLean.IsoIdemElem (Matrix.single (0 : Fin 3) 0 (1 : Tn) : Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (0 : Fin 3) 0 f + Matrix.single (2 : Fin 3) 2 (1 - e)) :=
    DartLean.IsoIdemElem.trans hζ
      (IsIdempotentElem.add hsf hse2
        (by rw [DartLean.single_mul_single_eq_zero h02, DartLean.single_mul_single_eq_zero h02.symm, add_zero])) hA hD
  -- add the third slot to each
  have hIII : DartLean.IsoIdemElem
      (Matrix.single (0 : Fin 3) 0 (1 : Tn) + Matrix.single (1 : Fin 3) 1 (1 - f) :
        Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (0 : Fin 3) 0 f + Matrix.single (2 : Fin 3) 2 (1 - e)
        + Matrix.single (1 : Fin 3) 1 (1 - f)) := by
    refine DartLean.IsoIdemElem.add hζ hsf1
      (IsIdempotentElem.add hsf hse2
        (by rw [DartLean.single_mul_single_eq_zero h02, DartLean.single_mul_single_eq_zero h02.symm, add_zero])) hsf1
      (DartLean.single_mul_single_eq_zero h01 _ _) (DartLean.single_mul_single_eq_zero h01.symm _ _) ?_ ?_ hII
      (DartLean.IsoIdemElem.refl hsf1)
    · rw [add_mul, DartLean.single_mul_single_eq_zero h01 _ _, DartLean.single_mul_single_eq_zero h12.symm _ _, add_zero]
    · rw [mul_add, DartLean.single_mul_single_eq_zero h01.symm _ _, DartLean.single_mul_single_eq_zero h12 _ _, add_zero]
  have hI : DartLean.IsoIdemElem
      (Matrix.single (0 : Fin 3) 0 (1 : Tn) + Matrix.single (2 : Fin 3) 2 (1 - e) :
        Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (0 : Fin 3) 0 f + Matrix.single (1 : Fin 3) 1 (1 - f)
        + Matrix.single (2 : Fin 3) 2 (1 - e)) := by
    refine DartLean.IsoIdemElem.add hζ hse2
      (IsIdempotentElem.add hsf hsf1
        (by rw [DartLean.single_mul_single_eq_zero h01, DartLean.single_mul_single_eq_zero h01.symm, add_zero])) hse2
      (DartLean.single_mul_single_eq_zero h02 _ _) (DartLean.single_mul_single_eq_zero h02.symm _ _) ?_ ?_ hB
      (DartLean.IsoIdemElem.refl hse2)
    · rw [add_mul, DartLean.single_mul_single_eq_zero h02 _ _, DartLean.single_mul_single_eq_zero h12 _ _, add_zero]
    · rw [mul_add, DartLean.single_mul_single_eq_zero h02.symm _ _, DartLean.single_mul_single_eq_zero h12.symm _ _, add_zero]
  -- the two right-hand sides agree
  have hswapRHS : (Matrix.single (0 : Fin 3) 0 f + Matrix.single (2 : Fin 3) 2 (1 - e)
        + Matrix.single (1 : Fin 3) 1 (1 - f) : Matrix (Fin 3) (Fin 3) Tn)
      = Matrix.single (0 : Fin 3) 0 f + Matrix.single (1 : Fin 3) 1 (1 - f)
        + Matrix.single (2 : Fin 3) 2 (1 - e) := by abel
  rw [hswapRHS] at hIII
  have hIV : DartLean.IsoIdemElem
      (Matrix.single (0 : Fin 3) 0 (1 : Tn) + Matrix.single (2 : Fin 3) 2 (1 - e) :
        Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (0 : Fin 3) 0 (1 : Tn) + Matrix.single (1 : Fin 3) 1 (1 - f)) :=
    DartLean.IsoIdemElem.trans
      (IsIdempotentElem.add hζ hse2
        (by rw [DartLean.single_mul_single_eq_zero h02, DartLean.single_mul_single_eq_zero h02.symm, add_zero]))
      (IsIdempotentElem.add hζ hsf1
        (by rw [DartLean.single_mul_single_eq_zero h01, DartLean.single_mul_single_eq_zero h01.symm, add_zero]))
      hI hIII.symm
  -- cancel the free block
  have hcancel : DartLean.IsoIdemElem (Matrix.single (2 : Fin 3) 2 (1 - e) : Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (1 : Fin 3) 1 (1 - f)) :=
    hasCancel1_single_one hsr (0 : Fin 3) _ _ hse2 hsf1
      (DartLean.single_mul_single_eq_zero h02 _ _) (DartLean.single_mul_single_eq_zero h02.symm _ _)
      (DartLean.single_mul_single_eq_zero h01 _ _) (DartLean.single_mul_single_eq_zero h01.symm _ _) hIV
  -- move `1 - f` back to slot 2 and descend
  have hfinal : DartLean.IsoIdemElem (Matrix.single (2 : Fin 3) 2 (1 - e) : Matrix (Fin 3) (Fin 3) Tn)
      (Matrix.single (2 : Fin 3) 2 (1 - f)) :=
    DartLean.IsoIdemElem.trans hse2 hsf2 hcancel (idemEquiv_single_slot hf')
  exact idemEquiv_of_single he' hf' hfinal

/-- **Goodearl, Corollary 4.7 (matrix case): `Mₙ(R)` is unit regular when `R` is.**

The von Neumann regularity of `Mₙ(R)` is taken as a hypothesis (it is `MP_2_P_14`). -/
theorem isUnitRegular_matrix (hR : IsUnitRegular R)
    (hreg : IsVonNeumannRegular (Matrix (Fin n) (Fin n) R)) :
    IsUnitRegular (Matrix (Fin n) (Fin n) R) :=
  isUnitRegular_of_idemEquiv_compl hreg fun _ _ he hf hef =>
    idemEquiv_one_sub_matrix hR he hf hef

end Main

end DartLean
