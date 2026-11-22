module

public import DartLean.Slop.EventuallyToeplitz.Gluing

@[expose] public section

namespace DartLean

namespace SterT54

/-! # Šter's Lemmas 5.1 and 5.3: clean companion-type matrices over an arbitrary ring

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38,
pp. 26–29.  Everything is `0`-indexed: Šter's `a_i` is column `k − 1`, his subdiagonal
`A_{i+1,i}` is `A (i+1) i`.

* `isCleanElem_companion` — **Lemma 5.1** (p. 26): subdiagonal `1, …, 1, b` with `b` right
  invertible (`bc = 1`), last column arbitrary, zeros elsewhere ⟹ clean.  `E` is the idempotent
  with first row `(1, …, 1, d)`, `d = ∑_{i<k−1} a_i + c a_{k−1} + c`; `P` is lower triangular with
  rows `(1,…,1,0,…,0)` (`i` ones) and last row `(b, …, b, 1)`; `P (A − E)` is upper triangular with
  `−1` on the diagonal.
* Lemma 5.3 is in `Lemma53.lean`.
* `isCleanElem_companion_scalar` — the same shape with `a` itself clean: Lemma 5.1 on the
  companion block glued to `a·I_s` by `isCleanElem_of_schur` (Šter's "ψ(t) ∈ F⟦X⟧" subcase of
  Case 2.1, p. 32).
-/

open P53 Matrix

variable {R : Type*} [Ring R]

/-- A strictly upper triangular matrix is nilpotent (over any ring). -/
theorem isNilpotent_of_upper {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hN : ∀ i j : Fin n, j.val ≤ i.val → N i j = 0) : IsNilpotent N := by
  have key : ∀ m : ℕ, ∀ i j : Fin n, j.val < i.val + m → (N ^ m) i j = 0 := by
    intro m
    induction m with
    | zero => intro i j h; rw [pow_zero, Matrix.one_apply_ne (fun e => by subst e; omega)]
    | succ m ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < i.val + m
      · rw [ih i l hl, zero_mul]
      · rw [hN l j (by omega), mul_zero]
  exact ⟨n, Matrix.ext fun i j => key n i j (by omega)⟩

/-- A strictly lower triangular matrix is nilpotent (over any ring). -/
theorem isNilpotent_of_lower {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hN : ∀ i j : Fin n, i.val ≤ j.val → N i j = 0) : IsNilpotent N := by
  have key : ∀ m : ℕ, ∀ i j : Fin n, i.val < j.val + m → (N ^ m) i j = 0 := by
    intro m
    induction m with
    | zero => intro i j h; rw [pow_zero, Matrix.one_apply_ne (fun e => by subst e; omega)]
    | succ m ih =>
      intro i j h
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : i.val ≤ l.val
      · rw [hN i l hl, zero_mul]
      · rw [ih l j (by omega), mul_zero]
  exact ⟨n, Matrix.ext fun i j => key n i j (by omega)⟩

/-- **Šter 2014, Lemma 5.1.** -/
theorem isCleanElem_companion {k : ℕ} (hk : 2 ≤ k) {b c : R} (hbc : b * c = 1)
    (A : Matrix (Fin k) (Fin k) R)
    (hA : ∀ i j : Fin k, j.val + 1 < k →
      A i j = if i.val = j.val + 1 then (if i.val + 1 = k then b else 1) else 0) :
    IsCleanElem A := by
  classical
  set L : Fin k := ⟨k - 1, by omega⟩ with hL
  set d : R := (∑ l : Fin k, if l.val + 1 < k then A l L else 0) + c * A L L + c with hd
  set E : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j => if i.val = 0 then (if j.val + 1 = k then d else 1) else 0 with hE
  set P : Matrix (Fin k) (Fin k) R := Matrix.of fun i l =>
    if i.val + 1 < k then (if l.val ≤ i.val then 1 else 0) else (if l.val + 1 < k then b else 1)
    with hP
  set Z : Fin k := ⟨0, by omega⟩ with hZ
  have hEidem : IsIdempotentElem E := by
    change E * E = E
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single Z]
    · simp only [hE, Matrix.of_apply, hZ]
      split_ifs <;> first | omega | simp
    · intro l _ hl
      have : l.val ≠ 0 := fun h => hl (Fin.ext h)
      simp [hE, this]
    · simp
  -- `P` is unipotent lower triangular
  have hPunit : IsUnit P := by
    have hnil := isNilpotent_of_lower (P - 1) fun i j hij => by
      rw [Matrix.sub_apply, Matrix.one_apply]
      simp only [hP, Matrix.of_apply]
      by_cases hij' : i = j
      · subst hij'; split_ifs <;> first | omega | simp
      · rw [ite_eq_right hij', sub_zero]
        have : i.val < j.val := lt_of_le_of_ne hij fun h => hij' (Fin.ext h)
        split_ifs <;> first | omega | rfl
    have := hnil.isUnit_one_add
    rwa [add_sub_cancel] at this
  -- `P (A − E)` is upper triangular with `−1` on the diagonal
  have hcol : ∀ l j : Fin k, j.val + 1 < k →
      (A - E) l j = (if l.val = j.val + 1 then (if l.val + 1 = k then b else 1) else 0)
        - (if l.val = 0 then 1 else 0) := by
    intro l j hj
    rw [Matrix.sub_apply, hA l j hj]
    simp only [hE, Matrix.of_apply]
    congr 1
    split_ifs <;> first | omega | rfl
  have hPX : ∀ i j : Fin k, j.val ≤ i.val → (P * (A - E)) i j = if i = j then -1 else 0 := by
    intro i j hji
    rw [Matrix.mul_apply]
    by_cases hj : j.val + 1 < k
    · simp_rw [hcol _ j hj, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩, Finset.sum_eq_single Z]
      · simp only [hP, Matrix.of_apply, hZ]
        by_cases hi : i.val + 1 < k
        · by_cases hij : i = j
          · subst hij; simp [hi]
          · have : j.val < i.val := lt_of_le_of_ne hji fun h => hij (Fin.ext h.symm)
            rw [ite_eq_right hij]
            split_ifs <;> first | omega | simp
        · rw [ite_eq_right (fun h : i = j => by subst h; omega)]
          split_ifs <;> first | omega | simp
      · intro l _ hl
        have : l.val ≠ 0 := fun h => hl (Fin.ext h)
        simp [this]
      · simp
      · intro l _ hl
        have : l.val ≠ j.val + 1 := fun h => hl (Fin.ext h)
        simp [this]
      · simp
    · -- `j` is the last column, hence so is `i`
      have hjL : j = L := Fin.ext (by simp [hL]; omega)
      have hiL : i = L := Fin.ext (by simp [hL]; omega)
      subst hjL hiL
      rw [ite_eq_left rfl]
      have hProw : ∀ l : Fin k, P L l = if l.val + 1 < k then b else 1 := fun l => by
        simp only [hP, Matrix.of_apply, hL]
        rw [ite_eq_right (by omega)]
      simp_rw [hProw, Matrix.sub_apply]
      have hEcol : ∀ l : Fin k, E l L = if l.val = 0 then d else 0 := fun l => by
        simp only [hE, Matrix.of_apply, hL]
        split_ifs <;> first | omega | rfl
      simp_rw [hEcol, mul_sub, Finset.sum_sub_distrib]
      have hsum2 : (∑ l : Fin k, (if l.val + 1 < k then b else 1) * (if l.val = 0 then d else 0))
          = b * d := by
        rw [Finset.sum_eq_single Z (fun l _ hl => by
          have : l.val ≠ 0 := fun h => hl (Fin.ext h)
          simp [this]) (by simp)]
        simp only [hZ, show (0 : ℕ) + 1 < k by omega, ite_true]
      have hsplit : (∑ l : Fin k, (if l.val + 1 < k then b else 1) * A l L)
          = b * (∑ l : Fin k, if l.val + 1 < k then A l L else 0) + A L L := by
        rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ L),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ L)]
        simp only [hL, show ¬ (k - 1 + 1 < k) by omega, ite_false, one_mul, mul_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        have : l.val + 1 < k := by
          have hne := Finset.ne_of_mem_erase hl
          have : l.val ≠ k - 1 := fun h => hne (Fin.ext h)
          omega
        simp [this]
      rw [hsum2, hsplit, hd]
      have hbc' : b * (c * A L L) = A L L := by rw [← mul_assoc, hbc, one_mul]
      rw [mul_add, mul_add, hbc', hbc]
      abel
  have hPXunit : IsUnit (P * (A - E)) := by
    have hnil := isNilpotent_of_upper (P * (A - E) + 1) fun i j hji => by
      rw [Matrix.add_apply, hPX i j hji, Matrix.one_apply]
      split_ifs <;> simp
    have h2 := hnil.neg.isUnit_one_add
    have h3 : 1 + -(P * (A - E) + 1) = -(P * (A - E)) := by abel
    rw [h3] at h2
    simpa using h2.neg
  refine ⟨E, A - E, hEidem, ?_, by abel⟩
  obtain ⟨Pu, hPu⟩ := hPunit
  have : A - E = (↑Pu⁻¹ : Matrix (Fin k) (Fin k) R) * (P * (A - E)) := by
    rw [← mul_assoc, ← hPu, Units.inv_mul, one_mul]
  rw [this]
  exact Pu⁻¹.isUnit.mul hPXunit

/-- The Lemma 5.3 shape with a clean scalar `a`: block triangular with clean diagonal blocks. -/
theorem isCleanElem_companion_scalar {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k) {a : R}
    (ha : IsCleanElem a) (A : Matrix (Fin k) (Fin k) R)
    (h1 : ∀ i j : Fin k, j.val + 1 < r → A i j = if i.val = j.val + 1 then 1 else 0)
    (h2 : ∀ i j : Fin k, j.val < r → r ≤ i.val → A i j = 0)
    (h3 : ∀ i j : Fin k, r ≤ i.val → r ≤ j.val → A i j = if i = j then a else 0) :
    IsCleanElem A := by
  have hrk' : r ≤ k := hrk.le
  have htl : IsCleanElem (tl hrk' A) :=
    isCleanElem_companion hr (b := 1) (c := 1) (one_mul 1) _ fun i j hj => by
      change A (Fin.castLE hrk' i) (Fin.castLE hrk' j) = _
      rw [h1 _ _ hj]
      simp
  obtain ⟨ε, u, hε, ⟨u', rfl⟩, hεu⟩ := htl
  obtain ⟨v, hv⟩ : ∃ v : Matrix (Fin r) (Fin r) R, v = ↑u'⁻¹ := ⟨_, rfl⟩
  refine isCleanElem_of_schur hrk' A hε (v := v) (by rw [hv]; exact u'.mul_inv)
    (by rw [hv]; exact u'.inv_mul) hεu ?_
  have hbl : bl hrk' A = 0 := by
    refine Matrix.ext fun p q => ?_
    exact h2 _ _ q.isLt (show r ≤ r + p.val by omega)
  have hbr : br hrk' A = Matrix.diagonal fun _ => a := by
    refine Matrix.ext fun p q => ?_
    change A (hi hrk' p) (hi hrk' q) = _
    rw [h3 _ _ (show r ≤ r + p.val by omega) (show r ≤ r + q.val by omega),
      Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right hpq, ite_eq_right]
      intro h
      exact hpq (Fin.ext (by have := congrArg Fin.val h; simp [hi] at this; omega))
  rw [hbl, Matrix.zero_mul, Matrix.zero_mul, sub_zero, hbr]
  obtain ⟨e, U, he, ⟨U0, rfl⟩, rfl⟩ := ha
  refine ⟨Matrix.diagonal fun _ => e, Matrix.diagonal fun _ => (U0 : R), ?_,
    ⟨⟨Matrix.diagonal fun _ => (U0 : R), Matrix.diagonal fun _ => ((U0⁻¹ : Rˣ) : R), ?_, ?_⟩,
      rfl⟩, ?_⟩
  · change _ * _ = _
    rw [Matrix.diagonal_mul_diagonal, he.eq]
  · rw [Matrix.diagonal_mul_diagonal, U0.mul_inv, Matrix.diagonal_one]
  · rw [Matrix.diagonal_mul_diagonal, U0.inv_mul, Matrix.diagonal_one]
  · rw [Matrix.diagonal_add]

end SterT54

end DartLean
