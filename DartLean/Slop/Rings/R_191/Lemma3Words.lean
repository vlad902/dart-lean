module

public import DartLean.Slop.Rings.R_190.NormalForm

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-! # The combinatorics behind Cedó–Rowen's Lemma 3

F. Cedó and L. H. Rowen, *Addendum to "Examples of semiperfect rings"*, Israel J. Math. **107**
(1998) 343–348, Lemma 3, asks for a block-index word `β_{j₁} ⋯ β_{j_{L+1}}` which

* is **nonzero** in `R_190`, i.e. avoids Rowen's long-product relators (`¬ BadL190`), and
* is **realizable** as a term of the geometric expansion of `x(n)⁻¹`, i.e. the associated walk
  `q₁ = 1`, `q_{t+1} = q_t - j_t + 2` stays inside the summation range `[0, m-1]` of the
  correction term `Σ_{i<m} xⁱ a b x^{-i-2}`.

This file is pure list/`Finset` combinatorics: it produces the word (a Zimin word flanked by two
`1`s), shows it is not bad, and shows it belongs to the index set `expSet` of words appearing in
the expansion.  The ring-theoretic half lives in `P_45.lean`. -/

namespace R_191

/-! ### Runs of small letters -/

/-- Length of the longest prefix of `l` all of whose entries are `≤ k`. -/
def preLE (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => if x ≤ k then preLE k l + 1 else 0

/-- Length of the longest contiguous run in `l` all of whose entries are `≤ k`. -/
def mxLE (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => max (preLE k (x :: l)) (mxLE k l)

theorem preLE_le_mxLE (k : ℕ) : ∀ l : List ℕ, preLE k l ≤ mxLE k l
  | [] => le_refl 0
  | _ :: _ => le_max_left _ _

theorem preLE_le_length (k : ℕ) : ∀ l : List ℕ, preLE k l ≤ l.length
  | [] => le_refl 0
  | x :: l => by
      have := preLE_le_length k l
      simp only [preLE, List.length_cons]
      split <;> omega

theorem mxLE_le_length (k : ℕ) : ∀ l : List ℕ, mxLE k l ≤ l.length
  | [] => le_refl 0
  | x :: l => by
      have h1 := preLE_le_length k (x :: l)
      have h2 := mxLE_le_length k l
      simp only [mxLE, List.length_cons] at *
      omega

theorem length_le_preLE {k : ℕ} : ∀ {t l : List ℕ}, t <+: l → (∀ i ∈ t, i ≤ k) →
    t.length ≤ preLE k l
  | [], l, _, _ => Nat.zero_le _
  | x :: t, [], h, _ => by simp at h
  | x :: t, y :: l, h, hle => by
      obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.mp h
      have hx : x ≤ k := hle x List.mem_cons_self
      have := length_le_preLE h' (fun i hi => hle i (List.mem_cons_of_mem _ hi))
      simp only [preLE, ite_eq_left hx, List.length_cons]
      omega

theorem length_le_mxLE {k : ℕ} : ∀ {t l : List ℕ}, t <:+: l → (∀ i ∈ t, i ≤ k) →
    t.length ≤ mxLE k l
  | t, [], h, _ => by
      rw [List.infix_nil.mp h]
      simp [mxLE]
  | t, y :: l, h, hle => by
      rcases List.infix_cons_iff.mp h with hp | hi
      · exact le_trans (length_le_preLE hp hle) (preLE_le_mxLE _ _)
      · exact le_trans (length_le_mxLE hi hle) (le_max_right _ _)

theorem preLE_append_gt {k c : ℕ} (hc : k < c) : ∀ A B : List ℕ,
    preLE k (A ++ c :: B) = preLE k A
  | [], B => by simp [preLE, Nat.not_le.mpr hc]
  | x :: A, B => by
      have := preLE_append_gt hc A B
      simp only [List.cons_append, preLE]
      split
      · omega
      · rfl

theorem mxLE_append_gt {k c : ℕ} (hc : k < c) : ∀ A B : List ℕ,
    mxLE k (A ++ c :: B) = max (mxLE k A) (mxLE k B)
  | [], B => by
      simp only [List.nil_append, mxLE, preLE, ite_eq_right (Nat.not_le.mpr hc)]
  | x :: A, B => by
      have h1 := preLE_append_gt hc (x :: A) B
      have h2 := mxLE_append_gt hc A B
      simp only [List.cons_append] at *
      simp only [mxLE, h1, h2]
      omega

theorem preLE_cons_le (k x : ℕ) (l : List ℕ) : preLE k (x :: l) ≤ preLE k l + 1 := by
  simp only [preLE]; split <;> omega

theorem mxLE_cons_le (k x : ℕ) (l : List ℕ) : mxLE k (x :: l) ≤ mxLE k l + 1 := by
  have h1 := preLE_cons_le k x l
  have h2 := preLE_le_mxLE k l
  simp only [mxLE]
  omega

theorem preLE_concat_le (k x : ℕ) : ∀ l : List ℕ, preLE k (l ++ [x]) ≤ preLE k l + 1
  | [] => by simp only [List.nil_append, preLE]; split <;> omega
  | y :: l => by
      have := preLE_concat_le k x l
      simp only [List.cons_append, preLE]
      split <;> omega

theorem mxLE_concat_le (k x : ℕ) : ∀ l : List ℕ, mxLE k (l ++ [x]) ≤ mxLE k l + 1
  | [] => by
      simp only [List.nil_append, mxLE, preLE]
      split <;> simp
  | y :: l => by
      have h1 := preLE_concat_le k x (y :: l)
      have h2 := mxLE_concat_le k x l
      simp only [List.cons_append] at *
      simp only [mxLE]
      omega

/-! ### The Zimin word -/

/-- The Zimin (sesquipower) word: `zim 0 = []`, `zim (n+1) = zim n ++ (n+1) :: zim n`. -/
def zim : ℕ → List ℕ
  | 0 => []
  | n + 1 => zim n ++ (n + 1) :: zim n

theorem zim_length : ∀ n : ℕ, (zim n).length + 1 = 2 ^ n
  | 0 => by simp [zim]
  | n + 1 => by
      have := zim_length n
      simp only [zim, List.length_append, List.length_cons, pow_succ]
      omega

theorem zim_pos : ∀ (n : ℕ), ∀ i ∈ zim n, 0 < i
  | 0 => by simp [zim]
  | n + 1 => by
      intro i hi
      simp only [zim, List.mem_append, List.mem_cons] at hi
      rcases hi with h | h | h
      · exact zim_pos n i h
      · omega
      · exact zim_pos n i h

theorem mxLE_zim (k : ℕ) : ∀ n : ℕ, mxLE k (zim n) + 1 ≤ 2 ^ k
  | 0 => by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      simp only [zim, mxLE]
      omega
  | n + 1 => by
      by_cases h : k < n + 1
      · have := mxLE_zim k n
        rw [zim, mxLE_append_gt h, max_self]
        omega
      · have h1 : mxLE k (zim (n + 1)) ≤ (zim (n + 1)).length := mxLE_le_length k _
        have h2 := zim_length (n + 1)
        have h3 : (2 : ℕ) ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega

/-! ### Cedó–Rowen's word -/

/-- Cedó–Rowen's block-index word for the exponent `m = n + 1`: a Zimin word flanked by `1`s.
For `m = 3` this is `[1, 1, 2, 1, 1]`, exactly the word of their Lemma 3's base case. -/
def crw (n : ℕ) : List ℕ := 1 :: (zim n ++ [1])

theorem crw_length (n : ℕ) : (crw n).length = 2 ^ n + 1 := by
  have := zim_length n
  simp only [crw, List.length_cons, List.length_append, List.length_nil]
  omega

theorem crw_pos (n : ℕ) : ∀ i ∈ crw n, 0 < i := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi'
  · omega
  · rcases List.mem_append.mp hi' with h | h
    · exact zim_pos n i h
    · rw [List.mem_singleton] at h
      omega

theorem crw_ne_nil (n : ℕ) : crw n ≠ [] := by simp [crw]

theorem crw_not_bad (n : ℕ) : ¬ BadL190 (crw n) := by
  rintro ⟨k, hk, t, ht, hlen, hle⟩
  have h1 : t.length ≤ mxLE k (crw n) := length_le_mxLE ht hle
  have h2 : mxLE k (crw n) ≤ mxLE k (zim n ++ [1]) + 1 := mxLE_cons_le k 1 _
  have h3 : mxLE k (zim n ++ [1]) ≤ mxLE k (zim n) + 1 := mxLE_concat_le k 1 _
  have h4 := mxLE_zim k n
  omega

/-- Cedó–Rowen's word as a legal block list. -/
def crwG (n : ℕ) : GL190 := ⟨crw n, crw_pos n, crw_not_bad n⟩

/-! ### The words occurring in the geometric expansion -/

/-- `expSet m k q` is the set of block-index words `[j₁, …, j_{k+1}]` occurring in the expansion
of `b x^(-q) vᵏ xᵐ a`, where `v = Σ_{p<m} xᵖ a b x^{-p-2}`.  Reading a letter `j` from a state `q`
consumes the summand `p = q - j` (so `p < m` is required) and moves to `p + 2`. -/
def expSet (m : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, q => if m < q then {[q - m]} else ∅
  | k + 1, q => (Finset.range m).biUnion fun p =>
      if p < q then (expSet m k (p + 2)).image (List.cons (q - p)) else ∅

theorem expSet_length (m : ℕ) : ∀ (k q : ℕ), ∀ l ∈ expSet m k q, l.length = k + 1
  | 0, q => by
      intro l hl
      simp only [expSet] at hl
      split at hl
      · rw [Finset.mem_singleton] at hl
        subst hl
        simp
      · simp at hl
  | k + 1, q => by
      intro l hl
      simp only [expSet, Finset.mem_biUnion] at hl
      obtain ⟨p, _, hl⟩ := hl
      split at hl
      · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
        have := expSet_length m k (p + 2) l' hl'
        simp [this]
      · simp at hl

theorem expSet_pos (m : ℕ) : ∀ (k q : ℕ), ∀ l ∈ expSet m k q, ∀ i ∈ l, 0 < i
  | 0, q => by
      intro l hl
      simp only [expSet] at hl
      split at hl
      · rename_i hq
        rw [Finset.mem_singleton] at hl
        subst hl
        intro i hi
        simp only [List.mem_singleton] at hi
        omega
      · simp at hl
  | k + 1, q => by
      intro l hl
      simp only [expSet, Finset.mem_biUnion] at hl
      obtain ⟨p, _, hl⟩ := hl
      split at hl
      · rename_i hp
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
        intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · omega
        · exact expSet_pos m k (p + 2) l' hl' i hi
      · simp at hl

/-! ### Admissible words -/

/-- `Adm m q l` says the walk reading the word `l` from state `q` stays legal: each letter `j`
consumes a summand index `q - j ∈ [0, m-1]` and moves to `q - j + 2`, and the final letter must
be read from state `m + j`. -/
def Adm (m : ℕ) : ℕ → List ℕ → Prop
  | _, [] => False
  | q, j :: l =>
      if l = [] then 1 ≤ j ∧ q = m + j
      else 1 ≤ j ∧ j ≤ q ∧ q - j < m ∧ Adm m (q - j + 2) l

theorem mem_expSet_of_adm (m : ℕ) : ∀ (l : List ℕ) (q : ℕ), Adm m q l →
    l ∈ expSet m (l.length - 1) q := by
  intro l
  induction l with
  | nil => intro q h; exact absurd h (by simp [Adm])
  | cons j l ih =>
      intro q h
      rcases eq_or_ne l [] with rfl | hne
      · simp only [Adm] at h
        obtain ⟨hj, rfl⟩ := h
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, expSet,
          ite_eq_left (by omega : m < m + j), Finset.mem_singleton]
        congr 1
        omega
      · simp only [Adm, ite_eq_right hne] at h
        obtain ⟨hj1, hjq, hqj, hrest⟩ := h
        have hlen : l.length = (l.length - 1) + 1 := by
          cases l with
          | nil => exact absurd rfl hne
          | cons _ _ => simp
        have hmem := ih (q - j + 2) hrest
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [hlen]
        simp only [expSet, Finset.mem_biUnion]
        refine ⟨q - j, Finset.mem_range.mpr hqj, ?_⟩
        rw [ite_eq_left (by omega : q - j < q)]
        refine Finset.mem_image.mpr ⟨l, hmem, ?_⟩
        congr 1
        omega

theorem adm_zim_append (m : ℕ) : ∀ (n q : ℕ) (rest : List ℕ), rest ≠ [] → 2 ≤ q →
    q + n ≤ m + 1 → Adm m (q + n) rest → Adm m q (zim n ++ rest) := by
  intro n
  induction n with
  | zero => intro q rest _ _ _ h; simpa [zim] using h
  | succ n ih =>
      intro q rest hrest hq hle h
      have hne : zim n ++ rest ≠ [] := by
        intro hc
        exact hrest (List.append_eq_nil_iff.mp hc).2
      rw [zim, List.append_assoc]
      refine ih q ((n + 1) :: (zim n ++ rest)) (by simp) hq (by omega) ?_
      simp only [Adm, ite_eq_right hne]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show q + n - (n + 1) + 2 = q + 1 by omega]
      refine ih (q + 1) rest hrest (by omega) (by omega) ?_
      rw [show q + 1 + n = q + (n + 1) by omega]
      exact h

theorem adm_crw (m : ℕ) (hm : 1 ≤ m) : Adm m 1 (crw (m - 1)) := by
  have hne : zim (m - 1) ++ [1] ≠ [] := by simp
  simp only [crw, Adm, ite_eq_right hne]
  refine ⟨le_refl 1, le_refl 1, by omega, ?_⟩
  rw [show 1 - 1 + 2 = 2 by omega]
  refine adm_zim_append m (m - 1) 2 [1] (by simp) (le_refl 2) (by omega) ?_
  simp only [Adm]
  exact ⟨le_refl 1, by omega⟩

/-- **The witness word is realizable**: Cedó–Rowen's word occurs in the `2^{m-1}`-fold expansion
started at `x⁻¹`. -/
theorem crw_mem_expSet (m : ℕ) (hm : 1 ≤ m) :
    crw (m - 1) ∈ expSet m (2 ^ (m - 1)) 1 := by
  have h := mem_expSet_of_adm m _ 1 (adm_crw m hm)
  rwa [crw_length, Nat.add_sub_cancel] at h

end R_191

end DartLean
