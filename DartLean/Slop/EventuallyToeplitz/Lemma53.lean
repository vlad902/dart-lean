module

public import DartLean.Slop.EventuallyToeplitz.Companion
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

namespace SterT54

/-! # Šter's Lemma 5.3

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38,
Lemma 5.3, pp. 27–29.  `0`-indexed, `k = r + s`, `r ≥ 2`, `s ≥ 1`:

`A = [[A₁, A₂], [0, a·I_s]]`, `A₁` the `r × r` companion block (subdiagonal ones, last column
`a₀, …, a_{r−1}`), `A₂` arbitrary, and `a − 1 =: b` **left** invertible, `c b = 1`.  With
`e = bc`, `f = 1 − e` (so `cf = 0 = fb`) and `d = ∑_{l<r} a_l − cˢ`, the idempotent is
`E = [[E₁, 0], [Y₁, I_s]]` (`E₁` has first row `(1, …, 1, d)`, `Y₁` has last column
`(−f, −fc, …, −fc^{s−1})`), and with `P = diag(P₁, I)` (`P₁` lower triangular of ones),
`P (A − E)` is block upper triangular at the split `r − 1`: an upper triangular block with `−1` on
the diagonal, and the `(s+1) × (s+1)` block
`T₃ = [[cˢ, x], [(f c^m)_m, b·I_s]]`, which is a unit: `Q₃ T₃ = [[cˢ, 0], [(f c^m)_m, b I]]` for the
unipotent `Q₃ = [[1, −x c], [0, I]]`, with two-sided inverse `[[bˢ, (b^m f)_m], [0, c I]]`
(`isUnit_T3`, checked by hand: the `(0,0)` entry telescopes, `Σ b^m f c^m = 1 − bˢcˢ`).
-/

open P53 Matrix

variable {R : Type*} [Ring R]

/-- A block upper triangular matrix with unit diagonal blocks is a unit. -/
theorem isUnit_of_blockTriangular {k p : ℕ} (hp : p ≤ k) (M : Matrix (Fin k) (Fin k) R)
    (hlow : ∀ i j : Fin k, j.val < p → p ≤ i.val → M i j = 0)
    (h1 : IsUnit (tl hp M)) (h2 : IsUnit (br hp M)) : IsUnit M := by
  set σ : Fin p ⊕ Fin (k - p) ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega)) with hσ
  have hblocks : M.submatrix σ σ = fromBlocks (tl hp M) (tr hp M) 0 (br hp M) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · exact hlow _ _ (by simp [σ]) (by simp [σ])
    · rfl
  obtain ⟨U1, hU1⟩ := h1
  obtain ⟨U2, hU2⟩ := h2
  have hu : IsUnit (M.submatrix σ σ) := by
    rw [hblocks]
    refine ⟨⟨fromBlocks (tl hp M) (tr hp M) 0 (br hp M),
      fromBlocks U1.inv (-(U1.inv * tr hp M * U2.inv)) 0 U2.inv, ?_, ?_⟩, rfl⟩
    · have a1 : tl hp M * U1.inv = 1 := by rw [← hU1]; exact U1.val_inv
      have a2 : br hp M * U2.inv = 1 := by rw [← hU2]; exact U2.val_inv
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_neg,
        ← Matrix.mul_assoc, a1, a2, Matrix.one_mul]
      rw [neg_add_cancel, neg_zero, zero_add, fromBlocks_one]
    · have b1 : U1.inv * tl hp M = 1 := by rw [← hU1]; exact U1.inv_val
      have b2 : U2.inv * br hp M = 1 := by rw [← hU2]; exact U2.inv_val
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.neg_mul,
        b1, b2, Matrix.mul_assoc, Matrix.mul_one]
      rw [add_neg_cancel, fromBlocks_one]
  have hM : M = reindexAlgEquiv ℕ R σ (M.submatrix σ σ) := by
    ext i j
    simp [coe_reindexAlgEquiv]
  rw [hM]
  exact hu.map _

/-- Upper triangular with `−1` on the diagonal ⟹ unit. -/
theorem isUnit_of_upper_neg_one {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hlow : ∀ i j : Fin n, j.val < i.val → N i j = 0) (hdiag : ∀ i, N i i = -1) : IsUnit N := by
  have hnil := isNilpotent_of_upper (N + 1) fun i j hji => by
    rw [Matrix.add_apply, Matrix.one_apply]
    rcases hji.lt_or_eq with h | h
    · rw [hlow i j h, ite_eq_right (fun e => by rw [e] at h; exact lt_irrefl _ h), add_zero]
    · have e : j = i := Fin.ext h
      subst e
      rw [hdiag, ite_eq_left rfl, neg_add_cancel]
  have h2 := hnil.neg.isUnit_one_add
  have h3 : 1 + -(N + 1) = -N := by abel
  rw [h3] at h2
  simpa using h2.neg

/-- The `(s+1) × (s+1)` block `T₃` of Šter's Lemma 5.3 is a unit. -/
theorem isUnit_T3 {m : ℕ} {b c f : R} (x : Fin m → R)
    (hcb : c * b = 1) (hf : f = 1 - b * c) (T : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h00 : T 0 0 = c ^ m) (h0s : ∀ j, T 0 j.succ = x j)
    (hs0 : ∀ i : Fin m, T i.succ 0 = f * c ^ (i : ℕ))
    (hss : ∀ i j : Fin m, T i.succ j.succ = if i = j then b else 0) : IsUnit T := by
  classical
  have hcf : c * f = 0 := by rw [hf, mul_sub, mul_one, ← mul_assoc, hcb, one_mul, sub_self]
  have hfb : f * b = 0 := by rw [hf, sub_mul, one_mul, mul_assoc, hcb, mul_one, sub_self]
  have hff : f * f = f := by
    rw [hf, sub_mul, one_mul, mul_sub, mul_one, mul_assoc, ← mul_assoc c b c, hcb, one_mul,
      sub_self, sub_zero]
  have hcpb : ∀ p q : ℕ, c ^ p * b ^ (p + q) = b ^ q := by
    intro p q
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, show p + 1 + q = (p + q) + 1 by omega, pow_succ', mul_assoc,
        ← mul_assoc c b, hcb, one_mul, ih]
  have hcpb' : ∀ p q : ℕ, c ^ (p + q) * b ^ q = c ^ p := by
    intro p q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show p + (q + 1) = (p + q) + 1 by omega, pow_succ, pow_succ', mul_assoc,
        ← mul_assoc c b, hcb, one_mul, ih]
  have hcpf : ∀ p : ℕ, c ^ (p + 1) * f = 0 := fun p => by rw [pow_succ, mul_assoc, hcf, mul_zero]
  have hfbp : ∀ p : ℕ, f * b ^ (p + 1) = 0 := fun p => by
    rw [pow_succ', ← mul_assoc, hfb, zero_mul]
  set Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : R) (fun j' => -(x j' * c)) j)
      (fun i' => if i'.succ = j then 1 else 0) i
  set T' : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j =>
    Fin.cases (Fin.cases (c ^ m) (fun _ => 0) j)
      (fun i' => Fin.cases (f * c ^ (i' : ℕ)) (fun j' => if i' = j' then b else 0) j) i
  set Z : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j =>
    Fin.cases (Fin.cases (b ^ m) (fun j' => b ^ (j' : ℕ) * f) j)
      (fun i' => Fin.cases 0 (fun j' => if i' = j' then c else 0) j) i
  have hQT : Q * T = T' := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Q, T', Matrix.mul_apply, Fin.sum_univ_succ, h00, h0s, hs0, hss] <;>
      simp [mul_assoc, hcb, ← mul_assoc c f, hcf]
  have hZT : Z * T' = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Z, T', Matrix.mul_apply, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ, mul_zero, zero_mul, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj]
    · have hterm : ∀ i : ℕ, b ^ i * f * (f * c ^ i) =
          b ^ i * c ^ i - b ^ (i + 1) * c ^ (i + 1) := by
        intro i
        rw [mul_assoc, ← mul_assoc f f, hff, hf, pow_succ, pow_succ']
        noncomm_ring
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun i => b ^ i * c ^ i - b ^ (i + 1) * c ^ (i + 1)) m,
        Finset.sum_range_sub']
      simp
    · rw [mul_assoc, hfb, mul_zero, ite_eq_right (Fin.succ_ne_zero j).symm]
    · rw [← mul_assoc, hcf, zero_mul]
    · split_ifs <;> simp [hcb]
  have hTZ : T' * Z = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Z, T', Matrix.mul_apply, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ, mul_zero, zero_mul, mul_ite, ite_mul, ite_self, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, ↓reduceIte, add_zero, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj]
    · simpa using hcpb m 0
    · obtain ⟨p, hp⟩ : ∃ p, m = (p + 1) + (j : ℕ) := ⟨m - j - 1, by omega⟩
      have e : c ^ m = c ^ ((p + 1) + (j : ℕ)) := by rw [← hp]
      rw [← mul_assoc, e, hcpb', hcpf, ite_eq_right (Fin.succ_ne_zero j).symm]
    · obtain ⟨p, hp⟩ : ∃ p, m = (i : ℕ) + (p + 1) := ⟨m - i - 1, by omega⟩
      have e : b ^ m = b ^ ((i : ℕ) + (p + 1)) := by rw [← hp]
      rw [mul_assoc, e, hcpb, hfbp]
    · rcases lt_trichotomy (i : ℕ) j with h | h | h
      · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
        obtain ⟨p, hp⟩ : ∃ p, (j : ℕ) = i + (p + 1) := ⟨j - i - 1, by omega⟩
        have : c ^ (i : ℕ) * b ^ (j : ℕ) = b ^ (p + 1) := by rw [hp, hcpb]
        rw [ite_eq_right hne, add_zero, mul_assoc, ← mul_assoc (c ^ (i : ℕ)), this, ← mul_assoc,
          hfbp, zero_mul, ite_eq_right hne]
      · have he : i = j := Fin.ext h
        subst he
        have : c ^ (i : ℕ) * b ^ (i : ℕ) = 1 := by simpa using hcpb' 0 i
        rw [ite_eq_left rfl, mul_assoc, ← mul_assoc (c ^ (i : ℕ)), this, one_mul, hff, hf, ite_eq_left rfl]
        abel
      · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
        obtain ⟨p, hp⟩ : ∃ p, (i : ℕ) = (p + 1) + j := ⟨i - j - 1, by omega⟩
        have : c ^ (i : ℕ) * b ^ (j : ℕ) = c ^ (p + 1) := by rw [hp, hcpb']
        rw [ite_eq_right hne, add_zero, mul_assoc, ← mul_assoc (c ^ (i : ℕ)), this, hcpf, mul_zero,
          ite_eq_right hne]
  have hQ : IsUnit Q := by
    have hN : Q - 1 = Matrix.of fun i j =>
        Fin.cases (Fin.cases (0 : R) (fun j' => -(x j' * c)) j) (fun _ => 0) i := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp only [Q, Matrix.sub_apply, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, one_apply_eq, sub_self, Fin.succ_inj, Matrix.one_apply, sub_eq_self, ite_eq_right_iff, ];
        first | done | (intro h; exact absurd h.symm (Fin.succ_ne_zero _))
    have hsq : (Q - 1) * (Q - 1) = 0 := by
      rw [hN]; ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ]
    have := (IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hsq]⟩ : IsUnit (1 + (Q - 1)))
    rwa [add_sub_cancel] at this
  obtain ⟨Qu, hQu⟩ := hQ
  have : T = (↑Qu⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * T' := by
    rw [← hQT, ← mul_assoc, ← hQu, Units.inv_mul, one_mul]
  rw [this]
  exact Qu⁻¹.isUnit.mul ⟨⟨T', Z, hTZ, hZT⟩, rfl⟩

/-- **Šter 2014, Lemma 5.3.** -/
theorem isCleanElem_lemma53 {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k) {a c : R}
    (hca : c * (a - 1) = 1) (A : Matrix (Fin k) (Fin k) R)
    (h1 : ∀ i j : Fin k, j.val + 1 < r → A i j = if i.val = j.val + 1 then 1 else 0)
    (h2 : ∀ i j : Fin k, j.val < r → r ≤ i.val → A i j = 0)
    (h3 : ∀ i j : Fin k, r ≤ i.val → r ≤ j.val → A i j = if i = j then a else 0) :
    IsCleanElem A := by
  classical
  set b : R := a - 1 with hb
  set f : R := 1 - b * c with hf
  have hcb : c * b = 1 := hca
  set s := k - r with hs
  set L : Fin k := ⟨r - 1, by omega⟩ with hL
  set Z : Fin k := ⟨0, by omega⟩ with hZ
  set d : R := (∑ l : Fin k, if l.val < r then A l L else 0) - c ^ s with hd
  set E : Matrix (Fin k) (Fin k) R := Matrix.of fun i j =>
    if i.val = 0 then (if j.val + 1 < r then 1 else if j.val + 1 = r then d else 0)
    else if i.val < r then 0
    else if j.val + 1 = r then -(f * c ^ (i.val - r)) else if j.val < r then 0
    else if i = j then 1 else 0 with hE
  have hE0 : ∀ j : Fin k, E Z j = if j.val + 1 < r then 1 else if j.val + 1 = r then d else 0 :=
    fun j => by simp [hE, hZ]
  have hEmid : ∀ i j : Fin k, i.val ≠ 0 → i.val < r → E i j = 0 := fun i j h0 hr' => by
    simp [hE, h0, hr']
  have hEbot : ∀ i j : Fin k, r ≤ i.val → E i j = if j.val + 1 = r then -(f * c ^ (i.val - r))
      else if j.val < r then 0 else if i = j then 1 else 0 := fun i j hi => by
    simp [hE, show i.val ≠ 0 by omega, show ¬ i.val < r by omega]
  -- `E` is idempotent
  have hEidem : IsIdempotentElem E := by
    change E * E = E
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    by_cases hi0 : i.val = 0
    · have hiZ : i = Z := Fin.ext hi0
      subst hiZ
      rw [Finset.sum_eq_single Z]
      · rw [hE0 Z, ite_eq_left (by simp [hZ]; omega), one_mul]
      · intro l _ hl
        have hl0 : l.val ≠ 0 := fun h => hl (Fin.ext h)
        by_cases hlr : l.val < r
        · rw [hEmid l j hl0 hlr, mul_zero]
        · rw [hE0 l, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
      · simp
    · by_cases hir : i.val < r
      · rw [hEmid i j hi0 hir]
        exact Finset.sum_eq_zero fun l _ => by rw [hEmid i l hi0 hir, zero_mul]
      · rw [Finset.sum_eq_single i]
        · rw [hEbot i i (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, one_mul]
        · intro l _ hl
          rw [hEbot i l (by omega)]
          by_cases hlL : l.val + 1 = r
          · rw [hEmid l j (by omega) (by omega), mul_zero]
          · rw [ite_eq_right hlL]
            by_cases hlr : l.val < r
            · rw [ite_eq_left hlr, zero_mul]
            · rw [ite_eq_right hlr, ite_eq_right (Ne.symm hl), zero_mul]
        · simp
  -- the unipotent `P`
  set P : Matrix (Fin k) (Fin k) R := Matrix.of fun i l =>
    if i.val < r then (if l.val ≤ i.val then 1 else 0) else (if l = i then 1 else 0) with hP
  have hPunit : IsUnit P := by
    have hnil := isNilpotent_of_lower (P - 1) fun i j hij => by
      rw [Matrix.sub_apply, Matrix.one_apply]
      simp only [hP, Matrix.of_apply]
      by_cases hij' : i = j
      · subst hij'; split_ifs <;> first | omega | simp
      · rw [ite_eq_right hij', sub_zero]
        have : i.val < j.val := lt_of_le_of_ne hij fun h => hij' (Fin.ext h)
        split_ifs with h1 h2 h3 <;> first | omega | rfl
    have := hnil.isUnit_one_add
    rwa [add_sub_cancel] at this
  set X : Matrix (Fin k) (Fin k) R := A - E with hX
  set M : Matrix (Fin k) (Fin k) R := P * X with hM
  have hMrow : ∀ i j : Fin k, M i j = if i.val < r then
      ∑ l : Fin k, (if l.val ≤ i.val then X l j else 0) else X i j := by
    intro i j
    rw [hM, Matrix.mul_apply]
    by_cases hir : i.val < r
    · rw [ite_eq_left hir]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hP, Matrix.of_apply, ite_eq_left hir]
      split_ifs <;> simp
    · rw [ite_eq_right hir, Finset.sum_eq_single i]
      · simp [hP, hir]
      · intro l _ hl
        simp [hP, hir, hl]
      · simp
  -- the columns `j < r − 1`
  have hXcol : ∀ l j : Fin k, j.val + 1 < r →
      X l j = (if l.val = j.val + 1 then 1 else 0) - (if l.val = 0 then 1 else 0) := by
    intro l j hj
    rw [hX, Matrix.sub_apply, h1 l j hj]
    congr 1
    by_cases hl0 : l.val = 0
    · have : l = Z := Fin.ext hl0
      subst this
      rw [hE0, ite_eq_left hj, ite_eq_left hl0]
    · rw [ite_eq_right hl0]
      by_cases hlr : l.val < r
      · exact hEmid l j hl0 hlr
      · rw [hEbot l j (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hMcol : ∀ i j : Fin k, i.val < r → j.val + 1 < r →
      M i j = (if j.val + 1 ≤ i.val then 1 else 0) - 1 := by
    intro i j hi hj
    rw [hMrow, ite_eq_left hi]
    simp_rw [hXcol _ j hj]
    have e1 : ∀ l : Fin k, (if l.val ≤ i.val then
        ((if l.val = j.val + 1 then (1 : R) else 0) - (if l.val = 0 then 1 else 0)) else 0) =
        (if l.val ≤ i.val ∧ l.val = j.val + 1 then 1 else 0) -
          (if l.val = 0 then 1 else 0) := by
      intro l
      by_cases h1' : l.val ≤ i.val
      · simp [h1']
      · have : l.val ≠ 0 := by omega
        simp [h1', this]
    simp_rw [e1]
    have hs1 : (∑ l : Fin k, if l.val ≤ i.val ∧ l.val = j.val + 1 then (1 : R) else 0) =
        if j.val + 1 ≤ i.val then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · simp
      · intro l _ hl
        have : l.val ≠ j.val + 1 := fun h => hl (Fin.ext h)
        simp [this]
      · simp
    have hs2 : (∑ l : Fin k, if l.val = 0 then (1 : R) else 0) = 1 := by
      rw [Finset.sum_eq_single Z]
      · simp [hZ]
      · intro l _ hl
        have : l.val ≠ 0 := fun h => hl (Fin.ext h)
        simp [this]
      · simp
    rw [Finset.sum_sub_distrib, hs1, hs2]
  have hp : r - 1 ≤ k := by omega
  have hMunit : IsUnit M := by
    refine isUnit_of_blockTriangular hp M ?_ ?_ ?_
    · intro i j hj hi
      by_cases hir : i.val < r
      · rw [hMcol i j hir (by omega), ite_eq_left (by omega), sub_self]
      · rw [hMrow, ite_eq_right hir, hXcol i j (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          sub_self]
    · refine isUnit_of_upper_neg_one _ (fun i j hji => ?_) (fun i => ?_)
      · change M _ _ = 0
        rw [hMcol _ _ (by simp; omega) (by simp; omega), ite_eq_left (by simp; omega), sub_self]
      · change M _ _ = -1
        rw [hMcol _ _ (by simp; omega) (by simp; omega), ite_eq_right (by simp), zero_sub]
    · -- the block `T₃`
      have hks : k - (r - 1) = s + 1 := by omega
      set e : Fin (s + 1) ≃ Fin (k - (r - 1)) := finCongr hks.symm with he
      set T : Matrix (Fin (s + 1)) (Fin (s + 1)) R := (br hp M).submatrix e e with hT
      have hTval : ∀ u w : Fin (s + 1), T u w =
          M ⟨r - 1 + u.val, by omega⟩ ⟨r - 1 + w.val, by omega⟩ := fun u w => rfl
      have hTu : IsUnit T := by
        refine isUnit_T3 (b := b) (c := c) (f := f)
          (fun w => M L ⟨r + w.val, by omega⟩) hcb rfl T ?_ ?_ ?_ ?_
        · -- `(0,0)`: `∑_{l<r} a_l − d = cˢ`
          rw [hTval]
          simp only [Fin.val_zero, add_zero]
          change M L L = c ^ s
          rw [hMrow, ite_eq_left (show L.val < r by simp [hL]; omega)]
          have e2 : ∀ l : Fin k, (if l.val ≤ L.val then X l L else 0) =
              (if l.val < r then A l L else 0) - (if l.val = 0 then d else 0) := by
            intro l
            rw [hX, Matrix.sub_apply]
            have hLv : L.val = r - 1 := rfl
            by_cases hl0 : l.val = 0
            · have : l = Z := Fin.ext hl0
              subst this
              rw [ite_eq_left (by rw [hLv]; omega), ite_eq_left (show Z.val < r by simp [hZ]; omega),
                ite_eq_left hl0, hE0, ite_eq_right (by rw [hLv]; omega), ite_eq_left (by rw [hLv]; omega)]
            · by_cases hlr : l.val < r
              · rw [ite_eq_left (by rw [hLv]; omega), ite_eq_left hlr, ite_eq_right hl0, hEmid l _ hl0 hlr,
                  sub_zero]
              · rw [ite_eq_right (by rw [hLv]; omega), ite_eq_right hlr, ite_eq_right hl0, sub_zero]
          simp_rw [e2]
          have hsd : (∑ l : Fin k, if l.val = 0 then d else 0) = d := by
            rw [Finset.sum_eq_single Z (fun l _ hl => by
              have : l.val ≠ 0 := fun h => hl (Fin.ext h)
              simp [this]) (by simp)]
            simp [hZ]
          rw [Finset.sum_sub_distrib, hsd, hd]
          abel
        · intro w
          rw [hTval]
          change M L ⟨r - 1 + (w.val + 1), by omega⟩ = M L ⟨r + w.val, by omega⟩
          congr 1
          exact Fin.ext (by simp; omega)
        · intro u
          rw [hTval]
          change M ⟨r - 1 + (u.val + 1), by omega⟩ L = f * c ^ (u : ℕ)
          set I : Fin k := ⟨r - 1 + (u.val + 1), by omega⟩ with hI
          have hIv : I.val = r + u.val := by simp [hI]; omega
          have hLv : L.val = r - 1 := rfl
          rw [hMrow, ite_eq_right (by omega), hX, Matrix.sub_apply, h2 I L (by omega) (by omega),
            hEbot I L (by omega), ite_eq_left (by omega)]
          rw [zero_sub, neg_neg]
          congr 2
          omega
        · intro u w
          rw [hTval]
          change M ⟨r - 1 + (u.val + 1), by omega⟩ ⟨r - 1 + (w.val + 1), by omega⟩ = _
          set I : Fin k := ⟨r - 1 + (u.val + 1), by omega⟩ with hI
          set J : Fin k := ⟨r - 1 + (w.val + 1), by omega⟩ with hJ
          have hIv : I.val = r + u.val := by simp [hI]; omega
          have hJv : J.val = r + w.val := by simp [hJ]; omega
          rw [hMrow, ite_eq_right (show ¬ I.val < r by omega), hX, Matrix.sub_apply,
            h3 I J (by omega) (by omega), hEbot I J (by omega),
            ite_eq_right (show ¬ (J.val + 1 = r) by omega), ite_eq_right (show ¬ J.val < r by omega)]
          by_cases huw : u = w
          · have hIJ : I = J := Fin.ext (by rw [hIv, hJv, huw])
            rw [ite_eq_left hIJ, ite_eq_left hIJ, ite_eq_left huw, hb]
          · have hne : I ≠ J := fun h => huw (Fin.ext (by have := congrArg Fin.val h; omega))
            rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right huw, sub_zero]
      have hbr : br hp M = reindexAlgEquiv ℕ R e T := by
        ext i j
        simp [coe_reindexAlgEquiv, hT]
      rw [hbr]
      exact hTu.map _
  refine ⟨E, X, hEidem, ?_, by rw [hX]; abel⟩
  obtain ⟨Pu, hPu⟩ := hPunit
  have : X = (↑Pu⁻¹ : Matrix (Fin k) (Fin k) R) * M := by
    rw [hM, ← mul_assoc, ← hPu, Units.inv_mul, one_mul]
  rw [this]
  exact Pu⁻¹.isUnit.mul hMunit

end SterT54

end DartLean
