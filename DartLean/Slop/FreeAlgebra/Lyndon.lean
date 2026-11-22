module

public import Mathlib.Data.List.Lex
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Lyndon words, Širšov's basic bracketings and the Chen–Fox–Lyndon factorization

Generic word combinatorics over a linearly ordered alphabet `β`, with words `List β` compared by
Mathlib's lexicographic order (a proper prefix is *smaller*).

* `IsLyndon w`: `w ≠ []` and `w` is strictly smaller than each of its proper rotations
  (`isLyndon_iff_lt_suffix`: equivalently, than each of its proper nonempty suffixes).
* `IsLyndon.append`: `x < y` Lyndon ⟹ `x ++ y` Lyndon.
* `exists_minSuffix_split`, `isLyndon_of_minSuffix_split`: the standard factorization.
* `word`, `IsBasic` on `FreeMagma β`: Širšov's basic bracketings (Širšov 1958, Lemma 1), in the
  "standard" convention: `[[v][w]]` is basic iff `vw` is Lyndon, `[v]`, `[w]` are basic, and if
  `[v] = [[v₁][v₂]]` then `w ≤ v₂`. `IsBasic.eq_of_word_eq` (uniqueness) and `exists_isBasic`
  (existence): every Lyndon word has exactly one basic bracketing.
* `exists_lyndonFactorization`, `lyndonFactorization_unique`: Chen–Fox–Lyndon — every word is
  uniquely a product of a *nonincreasing* sequence of Lyndon words.
* `wellFounded_sameLength_gt`: over an alphabet with `WellFoundedGT`, "same length and
  lexicographically larger" is well founded.

Cohn (1961, p. 544) uses the mirror conventions (regular words are *greater* than their rotations,
and a proper prefix is *larger*); `DartLean/Slop/Counterexamples/Issue204/Words.lean` translates.
-/

namespace DartLean.Lyndon

open List

variable {β : Type*} [LinearOrder β]

/-! ### The lexicographic order on words -/

section Order

/-- `u` is lexicographically below `v` at a genuine difference: past a common prefix `p`, `u`
continues with a smaller letter than `v`. -/
def LtAt (u v : List β) : Prop :=
  ∃ (p s t : List β) (x y : β), x < y ∧ u = p ++ x :: s ∧ v = p ++ y :: t

theorem LtAt.append {u v : List β} (h : LtAt u v) (x y : List β) : LtAt (u ++ x) (v ++ y) := by
  obtain ⟨p, s, t, c, d, hcd, rfl, rfl⟩ := h
  exact ⟨p, s ++ x, t ++ y, c, d, hcd, by simp, by simp⟩

theorem ltAt_cons_cons {c d : β} {u v : List β} :
    LtAt (c :: u) (d :: v) ↔ c < d ∨ c = d ∧ LtAt u v := by
  constructor
  · rintro ⟨p, s, t, x, y, hxy, hu, hv⟩
    cases p with
    | nil =>
      simp only [nil_append, cons.injEq] at hu hv
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      exact Or.inl hxy
    | cons e p =>
      simp only [cons_append, cons.injEq] at hu hv
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      exact Or.inr ⟨rfl, p, s, t, x, y, hxy, rfl, rfl⟩
  · rintro (h | ⟨rfl, p, s, t, x, y, hxy, rfl, rfl⟩)
    · exact ⟨[], u, v, c, d, h, rfl, rfl⟩
    · exact ⟨c :: p, s, t, x, y, hxy, rfl, rfl⟩

theorem not_ltAt_nil_left (v : List β) : ¬ LtAt [] v := by
  rintro ⟨p, s, t, x, y, -, h, -⟩
  simp at h

theorem not_ltAt_nil_right (u : List β) : ¬ LtAt u [] := by
  rintro ⟨p, s, t, x, y, -, -, h⟩
  simp at h

/-- The two ways of being lexicographically smaller: a proper prefix, or a smaller letter at the
first difference. -/
theorem lt_iff_ltAt {u v : List β} : u < v ↔ (∃ z, z ≠ [] ∧ v = u ++ z) ∨ LtAt u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [not_ltAt_nil_left]
    | cons d v => simp
  | cons c u ih =>
    cases v with
    | nil => simp [not_ltAt_nil_right]
    | cons d v =>
      rw [List.cons_lt_cons_iff, ltAt_cons_cons, ih]
      constructor
      · rintro (h | ⟨rfl, ⟨z, hz, rfl⟩ | h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · rintro (⟨z, hz, h⟩ | h | ⟨rfl, h⟩)
        · simp only [cons_append, cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr ⟨rfl, Or.inl ⟨z, hz, rfl⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Or.inr h⟩

theorem LtAt.lt {u v : List β} (h : LtAt u v) : u < v := lt_iff_ltAt.2 (Or.inr h)

theorem lt_append_of_ne_nil (u : List β) {z : List β} (hz : z ≠ []) : u < u ++ z :=
  lt_iff_ltAt.2 (Or.inl ⟨z, hz, rfl⟩)

theorem le_append (u z : List β) : u ≤ u ++ z := by
  rcases eq_or_ne z [] with rfl | hz
  · simp
  · exact (lt_append_of_ne_nil u hz).le

/-- If `u < v` and `v` is not longer than `u`, the comparison happens at a genuine difference. -/
theorem ltAt_of_lt_of_length_le {u v : List β} (h : u < v) (hl : v.length ≤ u.length) :
    LtAt u v := by
  rcases lt_iff_ltAt.1 h with ⟨z, hz, rfl⟩ | h
  · simp only [length_append] at hl
    have : z.length ≠ 0 := by simpa using hz
    omega
  · exact h

theorem append_lt_append_left_iff (l : List β) {a b : List β} : l ++ a < l ++ b ↔ a < b := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

theorem append_le_append_left_iff (l : List β) {a b : List β} : l ++ a ≤ l ++ b ↔ a ≤ b := by
  simp only [← not_lt, append_lt_append_left_iff]

/-- Comparing concatenations whose first factors have equal length. -/
theorem append_lt_append_iff_of_length_eq {u t : List β} (hl : u.length = t.length)
    (x y : List β) : u ++ x < t ++ y ↔ u < t ∨ u = t ∧ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy u t with h' | rfl | h'
    · exact Or.inl h'
    · exact Or.inr ⟨rfl, (append_lt_append_left_iff u).1 h⟩
    · exact absurd h (not_lt_of_gt ((ltAt_of_lt_of_length_le h' hl.le).append y x).lt)
  · rintro (h | ⟨rfl, h⟩)
    · exact ((ltAt_of_lt_of_length_le h hl.ge).append x y).lt
    · exact (append_lt_append_left_iff u).2 h

theorem append_le_append_of_length_eq {u t x y : List β} (hl : u.length = t.length)
    (hut : u ≤ t) (hxy : x ≤ y) : u ++ x ≤ t ++ y := by
  rw [← not_lt, append_lt_append_iff_of_length_eq hl.symm]
  rintro (h | ⟨rfl, h⟩)
  · exact absurd hut (not_le_of_gt h)
  · exact absurd hxy (not_le_of_gt h)

theorem append_lt_append_of_length_eq_of_ne {u t x y : List β} (hl : u.length = t.length)
    (hut : u ≤ t) (hxy : x ≤ y) (hne : u ≠ t ∨ x ≠ y) : u ++ x < t ++ y := by
  rw [append_lt_append_iff_of_length_eq hl]
  rcases hne with h | h
  · exact Or.inl (lt_of_le_of_ne hut h)
  · rcases eq_or_lt_of_le hut with rfl | h'
    · exact Or.inr ⟨rfl, lt_of_le_of_ne hxy h⟩
    · exact Or.inl h'

end Order

/-! ### Lyndon words -/

/-- A **Lyndon word**: nonempty and strictly smaller than each of its proper rotations. -/
def IsLyndon (w : List β) : Prop :=
  w ≠ [] ∧ ∀ u v : List β, u ≠ [] → v ≠ [] → u ++ v = w → w < v ++ u

theorem IsLyndon.ne_nil {w : List β} (h : IsLyndon w) : w ≠ [] := h.1

/-- Lyndon words are exactly the nonempty words smaller than all their proper nonempty suffixes. -/
theorem isLyndon_iff_lt_suffix {w : List β} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ u v : List β, u ≠ [] → v ≠ [] → u ++ v = w → w < v := by
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun u v hu hv huv => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun u v hu hv huv => ?_⟩⟩
  · subst huv
    by_contra hlt
    have hvw : v < u ++ v := by
      refine lt_of_le_of_ne (not_lt.1 hlt) fun h' => ?_
      have := congrArg List.length h'
      simp only [length_append] at this
      have : u.length ≠ 0 := by simpa using hu
      omega
    rcases lt_iff_ltAt.1 hvw with ⟨z, hz, hz'⟩ | hat
    · -- `u ++ v = v ++ z`, `|z| = |u|`
      have hzl : z.length = u.length := by
        have := congrArg List.length hz'
        simp only [length_append] at this
        omega
      have h1 := h v z (by rintro rfl; exact hv rfl) hz hz'.symm
      have h2 := h u v hu hv rfl
      rw [hz'] at h2
      have h2' : z < u := (append_lt_append_left_iff v).1 h2
      rw [append_lt_append_iff_of_length_eq hzl.symm] at h1
      rcases h1 with h1 | ⟨-, h1⟩
      · exact lt_asymm h1 h2'
      · exact lt_irrefl _ h1
    · have := (hat.append u []).lt
      simp only [append_nil] at this
      exact lt_asymm this (h u v hu hv rfl)
  · have hlt := h u v hu hv huv
    have hl : v.length ≤ w.length := by
      rw [← huv, length_append]; omega
    have := (ltAt_of_lt_of_length_le hlt hl).append [] u
    simpa using this.lt

theorem IsLyndon.lt_suffix {w : List β} (h : IsLyndon w) {u v : List β} (hu : u ≠ [])
    (hv : v ≠ []) (huv : u ++ v = w) : w < v :=
  (isLyndon_iff_lt_suffix.1 h).2 u v hu hv huv

theorem IsLyndon.le_suffix {w : List β} (h : IsLyndon w) {u v : List β} (hv : v ≠ [])
    (huv : u ++ v = w) : w ≤ v := by
  rcases eq_or_ne u [] with rfl | hu
  · simp only [nil_append] at huv; exact huv ▸ le_rfl
  · exact (h.lt_suffix hu hv huv).le

theorem isLyndon_singleton (c : β) : IsLyndon [c] := by
  refine ⟨by simp, fun u v hu hv huv => ?_⟩
  have := congrArg List.length huv
  simp only [length_append, length_singleton] at this
  have : u.length ≠ 0 := by simpa using hu
  have : v.length ≠ 0 := by simpa using hv
  omega

/-- A Lyndon word of length `≥ 2` has some letter strictly larger than its first one. -/
theorem IsLyndon.exists_gt_head {c : β} {t : List β} (h : IsLyndon (c :: t)) (ht : t ≠ []) :
    ∃ d ∈ t, c < d := by
  obtain ⟨t', d, rfl⟩ := List.eq_nil_or_concat t |>.resolve_left ht
  have := h.lt_suffix (u := c :: t') (v := [d]) (by simp) (by simp) (by simp)
  rw [List.cons_lt_cons_iff] at this
  rcases this with h' | ⟨-, h'⟩
  · exact ⟨d, by simp, h'⟩
  · simp at h'

/-- **Concatenation**: if `x < y` are Lyndon, so is `x ++ y`. -/
theorem IsLyndon.append {x y : List β} (hx : IsLyndon x) (hy : IsLyndon y) (hxy : x < y) :
    IsLyndon (x ++ y) := by
  have key : x ++ y < y := by
    rcases lt_iff_ltAt.1 hxy with ⟨z, hz, rfl⟩ | hat
    · exact (append_lt_append_left_iff x).2 (hy.lt_suffix hx.ne_nil hz rfl)
    · simpa using (hat.append y []).lt
  refine isLyndon_iff_lt_suffix.2 ⟨by simp [hx.ne_nil], fun p s hp hs hps => ?_⟩
  rcases List.append_eq_append_iff.1 hps with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · rcases eq_or_ne a' [] with rfl | ha'
    · simpa using key
    · have h1 := hx.lt_suffix hp ha' rfl
      have hl : a'.length ≤ (p ++ a').length := by simp
      simpa [append_assoc] using ((ltAt_of_lt_of_length_le h1 hl).append y y).lt
  · rcases eq_or_ne c' [] with rfl | hc'
    · simpa using key
    · exact key.trans (hy.lt_suffix hc' hs rfl)

/-! ### The standard factorization -/

/-- A word of length `≥ 2` has a lexicographically least proper nonempty suffix. -/
theorem exists_minSuffix_split {w : List β} (hw : 2 ≤ w.length) :
    ∃ u v : List β, u ≠ [] ∧ v ≠ [] ∧ u ++ v = w ∧
      ∀ u' v' : List β, u' ≠ [] → v' ≠ [] → u' ++ v' = w → v ≤ v' := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Ioo 0 w.length) (fun k => w.drop k)
    ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioo] at hk
  refine ⟨w.take k, w.drop k, ?_, ?_, take_append_drop k w, fun u' v' hu' hv' huv => ?_⟩
  · rw [← length_pos_iff, length_take]; omega
  · rw [← length_pos_iff, length_drop]; omega
  · have hdrop : v' = w.drop u'.length := by rw [← huv, drop_left]
    have hl := congrArg List.length huv
    simp only [length_append] at hl
    have h1 : u'.length ≠ 0 := by simpa using hu'
    have h2 : v'.length ≠ 0 := by simpa using hv'
    rw [hdrop]
    exact hmin _ (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)

/-- In the standard factorization `w = u v` of a Lyndon word (`v` the least proper suffix), both
factors are Lyndon. -/
theorem isLyndon_of_minSuffix_split {w u v : List β} (hw : IsLyndon w) (hu : u ≠ [])
    (hv : v ≠ []) (huv : u ++ v = w)
    (hmin : ∀ u' v' : List β, u' ≠ [] → v' ≠ [] → u' ++ v' = w → v ≤ v') :
    IsLyndon u ∧ IsLyndon v := by
  constructor
  · refine isLyndon_iff_lt_suffix.2 ⟨hu, fun p y hp hy hpy => ?_⟩
    by_contra hlt
    have hyu : y < u := by
      refine lt_of_le_of_ne (not_lt.1 hlt) fun h' => ?_
      have := congrArg List.length hpy
      rw [h'] at this
      simp only [length_append] at this
      have : p.length ≠ 0 := by simpa using hp
      omega
    have hsuf : w < y ++ v := hw.lt_suffix hp (by simp [hy]) (by rw [← huv, ← hpy, append_assoc])
    rcases lt_iff_ltAt.1 hyu with ⟨z, hz, rfl⟩ | hat
    · rw [← huv, append_assoc, append_lt_append_left_iff] at hsuf
      have := hmin y (z ++ v) hy (by simp [hz]) (by rw [← huv, append_assoc])
      exact absurd hsuf (not_lt_of_ge this)
    · have := (hat.append v v).lt
      rw [huv] at this
      exact lt_asymm this hsuf
  · refine isLyndon_iff_lt_suffix.2 ⟨hv, fun p s hp hs hps => ?_⟩
    have h1 := hmin (u ++ p) s (by simp [hu]) hs (by rw [append_assoc, hps, huv])
    refine lt_of_le_of_ne h1 fun h' => ?_
    have := congrArg List.length hps
    rw [h'] at this
    simp only [length_append] at this
    have : p.length ≠ 0 := by simpa using hp
    omega

/-! ### Širšov's basic bracketings -/

omit [LinearOrder β] in
/-- The word obtained from a bracketing by omitting the brackets. -/
def word : FreeMagma β → List β
  | .of x => [x]
  | .mul s t => word s ++ word t

omit [LinearOrder β] in
@[simp] theorem word_of (x : β) : word (FreeMagma.of x) = [x] := rfl

omit [LinearOrder β] in
@[simp] theorem word_mul (s t : FreeMagma β) : word (s * t) = word s ++ word t := rfl

omit [LinearOrder β] in
theorem word_mul' (s t : FreeMagma β) : word (FreeMagma.mul s t) = word s ++ word t := rfl

omit [LinearOrder β] in
theorem word_ne_nil : ∀ t : FreeMagma β, word t ≠ []
  | .of _ => by simp
  | .mul s t => by rw [show FreeMagma.mul s t = s * t from rfl, word_mul]; simp [word_ne_nil s]

/-- **Širšov's basic bracketings**, standard convention: a letter is basic; `[[v][w]]` is basic
iff `vw` is Lyndon, `[v]`, `[w]` are basic, and if `[v] = [[v₁][v₂]]` then `w ≤ v₂`. -/
def IsBasic : FreeMagma β → Prop
  | .of _ => True
  | .mul s t => IsLyndon (word s ++ word t) ∧ IsBasic s ∧ IsBasic t ∧
      ∀ s₁ s₂, s = s₁ * s₂ → word t ≤ word s₂

theorem IsBasic.isLyndon : ∀ {t : FreeMagma β}, IsBasic t → IsLyndon (word t)
  | .of x, _ => isLyndon_singleton x
  | .mul _ _, h => h.1

/-- In a basic product `[[v][w]]`, `w` is the least proper nonempty suffix of `vw`. -/
theorem IsBasic.right_le_suffix : ∀ {s t : FreeMagma β}, IsBasic (s * t) →
    ∀ p q : List β, p ≠ [] → q ≠ [] → p ++ q = word s ++ word t → word t ≤ q
  | s, t, h, p, q, hp, hq, hpq => by
    obtain ⟨-, hs, ht, h3⟩ := h
    rcases List.append_eq_append_iff.1 hpq with ⟨a', hv, rfl⟩ | ⟨c', rfl, hw⟩
    · rcases eq_or_ne a' [] with rfl | ha'
      · simp
      · cases s with
        | of x =>
          have := congrArg List.length hv
          simp only [word_of, length_singleton, length_append] at this
          have : p.length ≠ 0 := by simpa using hp
          have : a'.length ≠ 0 := by simpa using ha'
          omega
        | mul s₁ s₂ =>
          have h1 : word s₂ ≤ a' := IsBasic.right_le_suffix hs p a' hp ha' hv.symm
          exact (h3 s₁ s₂ rfl).trans (h1.trans (le_append a' _))
    · rcases eq_or_ne c' [] with rfl | hc'
      · simp only [nil_append] at hw; exact hw ▸ le_rfl
      · exact (ht.isLyndon.lt_suffix hc' hq hw.symm).le

/-- **Širšov's Lemma 1 (uniqueness)**: a word has at most one basic bracketing. -/
theorem IsBasic.eq_of_word_eq : ∀ {t t' : FreeMagma β}, IsBasic t → IsBasic t' →
    word t = word t' → t = t'
  | .of x, .of y, _, _, h => by
      simp only [word_of, List.cons.injEq, and_true] at h
      rw [h]
  | .of x, .mul s t, _, _, h => by
    have := congrArg List.length h
    simp only [word_of, length_singleton, word_mul', length_append] at this
    have := word_ne_nil s; have := word_ne_nil t
    have : (word s).length ≠ 0 := by simpa using word_ne_nil s
    have : (word t).length ≠ 0 := by simpa using word_ne_nil t
    omega
  | .mul s t, .of x, _, _, h => by
    have := congrArg List.length h
    simp only [word_of, length_singleton, word_mul', length_append] at this
    have : (word s).length ≠ 0 := by simpa using word_ne_nil s
    have : (word t).length ≠ 0 := by simpa using word_ne_nil t
    omega
  | .mul s t, .mul s' t', h, h', hw => by
    have e1 := h.right_le_suffix (word s') (word t') (word_ne_nil _) (word_ne_nil _) hw.symm
    have e2 := h'.right_le_suffix (word s) (word t) (word_ne_nil _) (word_ne_nil _) hw
    have ht : word t = word t' := le_antisymm e1 e2
    simp only [word_mul'] at hw
    rw [ht] at hw
    have hs : word s = word s' := List.append_cancel_right hw
    rw [IsBasic.eq_of_word_eq h.2.1 h'.2.1 hs, IsBasic.eq_of_word_eq h.2.2.1 h'.2.2.1 ht]

/-- **Širšov's Lemma 1 (existence)**: every Lyndon word has a basic bracketing. -/
theorem exists_isBasic : ∀ (n : ℕ) (w : List β), w.length = n → IsLyndon w →
    ∃ t : FreeMagma β, IsBasic t ∧ word t = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    rcases lt_or_ge w.length 2 with h2 | h2
    · match w, hw.ne_nil, h2 with
      | [x], _, _ => exact ⟨.of x, trivial, rfl⟩
      | _ :: _ :: _, _, h2 => simp at h2; omega
    · obtain ⟨u, v, hu, hv, huv, hmin⟩ := exists_minSuffix_split h2
      obtain ⟨hlu, hlv⟩ := isLyndon_of_minSuffix_split hw hu hv huv hmin
      have hlen := congrArg List.length huv
      simp only [length_append] at hlen
      have hu0 : u.length ≠ 0 := by simpa using hu
      have hv0 : v.length ≠ 0 := by simpa using hv
      obtain ⟨tu, htu, rfl⟩ := ih u.length (by omega) u rfl hlu
      obtain ⟨tv, htv, rfl⟩ := ih v.length (by omega) v rfl hlv
      refine ⟨tu * tv, ⟨by simpa [huv] using hw, htu, htv, ?_⟩, by simpa using huv⟩
      rintro s₁ s₂ rfl
      by_contra hlt
      have hlt : word s₂ < word tv := lt_of_not_ge hlt
      have hl2 : IsLyndon (word s₂ ++ word tv) := htu.2.2.1.isLyndon.append htv.isLyndon hlt
      have hsuf : word s₂ ++ word tv < word tv :=
        hl2.lt_suffix (word_ne_nil _) (word_ne_nil _) rfl
      have := hmin (word s₁) (word s₂ ++ word tv) (word_ne_nil _) (by simp [word_ne_nil])
        (by rw [← huv]; simp)
      exact absurd hsuf (not_lt_of_ge this)

theorem exists_isBasic_of_isLyndon {w : List β} (hw : IsLyndon w) :
    ∃ t : FreeMagma β, IsBasic t ∧ word t = w :=
  exists_isBasic _ w rfl hw

/-! ### The Chen–Fox–Lyndon factorization -/

/-- Inserting a Lyndon word in front of a nonincreasing Lyndon factorization. -/
theorem exists_lyndonFactorization_cons : ∀ (l : List (List β)) (x : List β), IsLyndon x →
    (∀ y ∈ l, IsLyndon y) → l.Pairwise (· ≥ ·) →
    ∃ l' : List (List β), (∀ y ∈ l', IsLyndon y) ∧ l'.Pairwise (· ≥ ·) ∧
      l'.flatten = x ++ l.flatten
  | [], x, hx, _, _ => ⟨[x], by simpa using hx, by simp, by simp⟩
  | y :: l, x, hx, hl, hp => by
    rcases lt_or_ge x y with hxy | hxy
    · obtain ⟨l', h1, h2, h3⟩ := exists_lyndonFactorization_cons l (x ++ y)
        (hx.append (hl y (by simp)) hxy) (fun z hz => hl z (by simp [hz])) hp.of_cons
      exact ⟨l', h1, h2, by simp [h3]⟩
    · refine ⟨x :: y :: l, ?_, ?_, by simp⟩
      · intro z hz
        simp only [mem_cons] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact hl z (by simpa using hz)
      · refine List.Pairwise.cons (fun z hz => ?_) hp
        simp only [mem_cons] at hz
        rcases hz with rfl | hz
        · exact hxy
        · exact le_trans (List.rel_of_pairwise_cons hp hz) hxy

/-- **Chen–Fox–Lyndon (existence)**: every word is a product of a nonincreasing sequence of
Lyndon words. -/
theorem exists_lyndonFactorization : ∀ w : List β,
    ∃ l : List (List β), (∀ y ∈ l, IsLyndon y) ∧ l.Pairwise (· ≥ ·) ∧ l.flatten = w
  | [] => ⟨[], by simp, by simp, by simp⟩
  | c :: w => by
    obtain ⟨l, h1, h2, h3⟩ := exists_lyndonFactorization w
    obtain ⟨l', h1', h2', h3'⟩ := exists_lyndonFactorization_cons l [c] (isLyndon_singleton c) h1 h2
    exact ⟨l', h1', h2', by simp [h3', h3]⟩

/-- If every factor of a Lyndon factorization is `≥ z`, every nonempty suffix of the product is
`≥ z`. -/
theorem le_suffix_of_forall_le : ∀ (l : List (List β)) (z : List β), (∀ y ∈ l, IsLyndon y) →
    (∀ y ∈ l, z ≤ y) → ∀ p q : List β, q ≠ [] → p ++ q = l.flatten → z ≤ q
  | [], _, _, _, p, q, hq, h => by
      simp only [flatten_nil, append_eq_nil_iff] at h
      exact absurd h.2 hq
  | y :: l, z, hl, hz, p, q, hq, h => by
    simp only [flatten_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a', hy, hq'⟩ | ⟨c', rfl, hc⟩
    · rcases eq_or_ne a' [] with rfl | ha'
      · simp only [nil_append] at hq'
        exact le_suffix_of_forall_le l z (fun y hy => hl y (by simp [hy]))
          (fun y hy => hz y (by simp [hy])) [] q hq (by simp [hq'])
      · rw [hq']
        exact (hz y (by simp)).trans
          (((hl y (by simp)).le_suffix ha' hy.symm).trans (le_append _ _))
    · exact le_suffix_of_forall_le l z (fun y hy => hl y (by simp [hy]))
        (fun y hy => hz y (by simp [hy])) c' q hq hc.symm

/-- **Chen–Fox–Lyndon (uniqueness)**. -/
theorem lyndonFactorization_unique : ∀ (n : ℕ) (l l' : List (List β)),
    l.flatten.length = n → (∀ y ∈ l, IsLyndon y) → l.Pairwise (· ≥ ·) →
    (∀ y ∈ l', IsLyndon y) → l'.Pairwise (· ≥ ·) → l.flatten = l'.flatten → l = l' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l l' hn hl hp hl' hp' h
    rcases List.eq_nil_or_concat l with rfl | ⟨l₀, z, rfl⟩
    · rcases List.eq_nil_or_concat l' with rfl | ⟨l₀', z', rfl⟩
      · rfl
      · simp only [flatten_nil, concat_eq_append, flatten_append, flatten_cons, append_nil,
          nil_eq, append_eq_nil_iff, flatten_eq_nil_iff] at h
        exact absurd h.2 (hl' z' (by simp)).ne_nil
    · rcases List.eq_nil_or_concat l' with rfl | ⟨l₀', z', rfl⟩
      · simp only [concat_eq_append, flatten_append, flatten_cons, flatten_nil, append_nil,
          append_eq_nil_iff, flatten_eq_nil_iff] at h
        exact absurd h.2 (hl z (by simp)).ne_nil
      · simp only [List.concat_eq_append] at *
        have hzmin : ∀ y ∈ l₀ ++ [z], z ≤ y := by
          intro y hy
          simp only [mem_append, mem_singleton] at hy
          rcases hy with hy | rfl
          · exact (List.pairwise_append.1 hp).2.2 y hy z (by simp)
          · exact le_rfl
        have hzmin' : ∀ y ∈ l₀' ++ [z'], z' ≤ y := by
          intro y hy
          simp only [mem_append, mem_singleton] at hy
          rcases hy with hy | rfl
          · exact (List.pairwise_append.1 hp').2.2 y hy z' (by simp)
          · exact le_rfl
        have e1 : z ≤ z' := le_suffix_of_forall_le _ z hl hzmin l₀'.flatten z'
          (hl' z' (by simp)).ne_nil (by simpa using h.symm)
        have e2 : z' ≤ z := le_suffix_of_forall_le _ z' hl' hzmin' l₀.flatten z
          (hl z (by simp)).ne_nil (by simpa using h)
        have hzz := le_antisymm e1 e2
        subst hzz
        simp only [flatten_append, flatten_cons, flatten_nil, append_nil] at h hn
        have h0 := List.append_cancel_right h
        have hz0 : z.length ≠ 0 := by simpa using (hl z (by simp)).ne_nil
        have := ih l₀.flatten.length (by rw [← hn, length_append]; omega) l₀ l₀' rfl
          (fun y hy => hl y (by simp [hy])) (List.pairwise_append.1 hp).1
          (fun y hy => hl' y (by simp [hy])) (List.pairwise_append.1 hp').1 h0
        rw [this]

/-! ### Well-foundedness -/

/-- Over an alphabet with no infinite ascending chains, "same length and lexicographically larger"
has no infinite chains either. -/
theorem wellFounded_sameLength_gt [WellFoundedGT β] :
    WellFounded (fun x y : List β => x.length = y.length ∧ y < x) := by
  let r := fun x y : List β => x.length = y.length ∧ y < x
  suffices H : ∀ n (w : List β), w.length = n → Acc r w from ⟨fun w => H _ w rfl⟩
  intro n
  induction n with
  | zero =>
    intro w hw
    refine ⟨_, fun x hx => ?_⟩
    rw [length_eq_zero_iff] at hw
    subst hw
    obtain ⟨h1, h2⟩ := hx
    rw [length_nil, length_eq_zero_iff] at h1
    subst h1
    exact absurd h2 (lt_irrefl _)
  | succ n ih =>
    have key : ∀ c : β, ∀ t : List β, t.length = n → Acc r (c :: t) := by
      intro c
      induction c using WellFoundedGT.induction with
      | _ c ihc =>
        intro t ht
        induction ih t ht with
        | intro t _ iht =>
          refine ⟨_, fun x hx => ?_⟩
          obtain ⟨hxl, hlt⟩ := hx
          match x, hxl, hlt with
          | d :: t', hxl, hlt =>
            simp only [length_cons, Nat.add_right_cancel_iff] at hxl
            rw [List.cons_lt_cons_iff] at hlt
            rcases hlt with h | ⟨rfl, h⟩
            · exact ihc d h t' (hxl.trans ht)
            · exact iht t' ⟨hxl, h⟩ (hxl.trans ht)
    intro w hw
    match w, hw with
    | c :: t, hw => exact key c t (by simpa using hw)

/-! ### Order-preserving relabelling of letters -/

section Map

variable {γ : Type*} [LinearOrder γ] {f : β → γ}

theorem map_lt_map_iff (hf : StrictMono f) {u v : List β} : u.map f < v.map f ↔ u < v := by
  refine ⟨fun h => ?_, List.map_lt fun _ _ h => hf h⟩
  by_contra h'
  rcases eq_or_lt_of_le (not_lt.1 h') with h'' | h''
  · rw [h''] at h; exact lt_irrefl _ h
  · exact lt_asymm h (List.map_lt (fun _ _ h => hf h) h'')

theorem map_le_map_iff (hf : StrictMono f) {u v : List β} : u.map f ≤ v.map f ↔ u ≤ v := by
  simp only [← not_lt, map_lt_map_iff hf]

theorem IsLyndon.map (hf : StrictMono f) {w : List β} (hw : IsLyndon w) : IsLyndon (w.map f) := by
  refine ⟨by simpa using hw.ne_nil, fun u' v' hu hv huv => ?_⟩
  obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 huv.symm
  rw [← List.map_append]
  exact List.map_lt (fun _ _ h => hf h)
    (hw.2 u v (by simpa using hu) (by simpa using hv) rfl)

omit [LinearOrder β] [LinearOrder γ] in
theorem word_map (f : β → γ) : ∀ t : FreeMagma β, word (FreeMagma.map f t) = (word t).map f
  | .of _ => rfl
  | .mul s t => by
    change word (FreeMagma.map f s * FreeMagma.map f t) = _
    rw [word_mul, word_map f s, word_map f t, word_mul', List.map_append]

theorem IsBasic.map (hf : StrictMono f) : ∀ {t : FreeMagma β}, IsBasic t →
    IsBasic (FreeMagma.map f t)
  | .of _, _ => trivial
  | .mul s t, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    change IsLyndon (word (FreeMagma.map f s) ++ word (FreeMagma.map f t)) ∧
      IsBasic (FreeMagma.map f s) ∧ IsBasic (FreeMagma.map f t) ∧
      ∀ s₁ s₂, FreeMagma.map f s = s₁ * s₂ → word (FreeMagma.map f t) ≤ word s₂
    refine ⟨?_, IsBasic.map hf h2, IsBasic.map hf h3, fun s₁ s₂ hs => ?_⟩
    · rw [word_map, word_map, ← List.map_append]; exact h1.map hf
    · cases s with
      | of x =>
        change FreeMagma.of (f x) = FreeMagma.mul s₁ s₂ at hs
        cases hs
      | mul s₁' s₂' =>
        change FreeMagma.mul (FreeMagma.map f s₁') (FreeMagma.map f s₂') = FreeMagma.mul s₁ s₂ at hs
        injection hs with e1 e2
        subst e2
        rw [word_map, word_map, map_le_map_iff hf]
        exact h4 s₁' s₂' rfl

end Map

end DartLean.Lyndon
