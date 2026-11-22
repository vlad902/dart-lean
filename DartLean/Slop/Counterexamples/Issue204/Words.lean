module

public import DartLean.Slop.FreeAlgebra.Lyndon

@[expose] public section

/-! # `R_205`, Cohn 1961 §6: letters, words, regular words and basic bracketings

Cohn, *Quadratic extensions of skew fields* (1961) p. 544 follows Širšov: the generators
`B = {a, b₀, b₁, …}` of `A = F⟨a, b₀, b₁, …⟩` are ordered `a < b₀ < b₁ < ⋯`, words are
"partially ordered lexicographically; thus any two words are comparable unless one is an initial
segment of the other" (`CohnLex`), a word `u` is **regular** if `u₂u₁ < u` for every proper
factorization `u = u₁u₂` (`IsRegular`), and for distinct regular `u = vv₁` one puts `u < v`
(`CohnLT`). A bracketing `[u]` is **basic** (`IsCohnBasic`) if (i) `u` is regular, (ii) if
`[u] = [[v][w]]` then `[v]`, `[w]` are basic, (iii) if `[u] = [[[v₁][v₂]][w]]` then `v₂ ≤ w`.

**Conventions.** Letters are `Letter := Option ℕ` (`none = a`, `some j = bⱼ`, matching
`OreDecomp.A`), but the `LinearOrder` on `Letter` is the *dual* of Cohn's: `⋯ < b₁ < b₀ < a`.
With this choice Mathlib's lexicographic order on `List Letter` is exactly the *reverse* of
Cohn's order on words (`cohnLT_iff : CohnLT u v ↔ v < u`), Cohn's regular words are exactly the
Lyndon words of `DartLean/Slop/FreeAlgebra/Lyndon.lean` (`isRegular_iff_isLyndon`), and Cohn's basic
bracketings are exactly Širšov's (`isCohnBasic_iff`). Cohn's definitions are stated literally
below and the translations are proved.
-/

namespace DartLean.R_205.Grade

open DartLean.Lyndon

/-- The letters of Cohn's `A = F⟨a, b₀, b₁, …⟩`: `none = a`, `some j = bⱼ` (as in `OreDecomp.A`). A
type synonym of `Option ℕ`, carrying the order dual to Cohn's (see the module docstring). -/
def Letter : Type := Option ℕ

namespace Letter

instance : DecidableEq Letter := inferInstanceAs (DecidableEq (Option ℕ))

/-- The letter `a`. -/
def a : Letter := (none : Option ℕ)

/-- The letter `bⱼ`. -/
def b (j : ℕ) : Letter := (some j : Option ℕ)

/-- Position in Cohn's order `a < b₀ < b₁ < ⋯`: `a ↦ 0`, `bⱼ ↦ j + 1`. -/
def rank (x : Letter) : ℕ := Option.elim (α := ℕ) x 0 (· + 1)

@[simp] theorem rank_a : rank a = 0 := rfl

@[simp] theorem rank_b (j : ℕ) : rank (b j) = j + 1 := rfl

theorem rank_injective : Function.Injective rank := by
  intro x y h
  change Option ℕ at x y
  cases x <;> cases y <;>
    simp only [rank, Option.elim_none, Option.elim_some, Nat.right_eq_add, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, Nat.add_right_cancel_iff] at h <;> first | rfl | (subst h; rfl)

theorem rank_eq_zero {x : Letter} : rank x = 0 ↔ x = a := by
  constructor
  · intro h; exact rank_injective (by simpa using h)
  · rintro rfl; rfl

instance : LinearOrder Letter :=
  LinearOrder.lift' (fun x => OrderDual.toDual (rank x)) fun _ _ h => rank_injective h

theorem lt_iff (x y : Letter) : x < y ↔ rank y < rank x := Iff.rfl

theorem le_iff (x y : Letter) : x ≤ y ↔ rank y ≤ rank x := Iff.rfl

instance : WellFoundedGT Letter :=
  Subrelation.wf (fun {x y} (h : y < x) => (lt_iff y x).1 h) (InvImage.wf rank wellFounded_lt)

/-- `a` is the *largest* letter for the dual order. -/
theorem le_a (x : Letter) : x ≤ a := by rw [le_iff]; simp

theorem lt_a {x : Letter} (hx : x ≠ a) : x < a := lt_of_le_of_ne (le_a x) hx

end Letter

/-! ### Cohn's orders -/

/-- Cohn's order on letters, `a < b₀ < b₁ < ⋯`. -/
def CohnLetterLT (x y : Letter) : Prop := x.rank < y.rank

theorem cohnLetterLT_iff {x y : Letter} : CohnLetterLT x y ↔ y < x := Iff.rfl

/-- Cohn's lexicographic *partial* order on words: `u` precedes `v` if, after a common initial
segment, `u` continues with a smaller letter. Two words one of which is an initial segment of the
other are incomparable. -/
def CohnLex (u v : List Letter) : Prop :=
  ∃ (p s t : List Letter) (x y : Letter), CohnLetterLT x y ∧ u = p ++ x :: s ∧ v = p ++ y :: t

theorem cohnLex_iff_ltAt {u v : List Letter} : CohnLex u v ↔ LtAt v u := by
  constructor
  · rintro ⟨p, s, t, x, y, h, rfl, rfl⟩; exact ⟨p, t, s, y, x, h, rfl, rfl⟩
  · rintro ⟨p, s, t, x, y, h, rfl, rfl⟩; exact ⟨p, t, s, y, x, h, rfl, rfl⟩

/-- For words of the same length Cohn's lexicographic order is the reverse of Mathlib's. -/
theorem cohnLex_iff_lt_of_length_eq {u v : List Letter} (h : u.length = v.length) :
    CohnLex u v ↔ v < u :=
  cohnLex_iff_ltAt.trans ⟨LtAt.lt, fun h' => ltAt_of_lt_of_length_le h' h.le⟩

/-- Cohn's (total) order on words: lexicographic, and `u < v` whenever `u = v v₁` with `v₁ ≠ 1`
(Cohn states the second clause for regular words; it extends the order to all words). -/
def CohnLT (u v : List Letter) : Prop := CohnLex u v ∨ ∃ v₁, v₁ ≠ [] ∧ u = v ++ v₁

/-- Cohn's non-strict order. -/
def CohnLE (u v : List Letter) : Prop := u = v ∨ CohnLT u v

theorem cohnLT_iff {u v : List Letter} : CohnLT u v ↔ v < u := by
  rw [CohnLT, cohnLex_iff_ltAt, lt_iff_ltAt, or_comm]

theorem cohnLE_iff {u v : List Letter} : CohnLE u v ↔ v ≤ u := by
  rw [CohnLE, cohnLT_iff, le_iff_eq_or_lt, eq_comm]

/-! ### Regular words -/

/-- Cohn's **regular** words: `u ≠ 1` and `u₂u₁ < u` for every proper factorization `u = u₁u₂`
(`u₁, u₂ ≠ 1`). (Cohn does not exclude the empty word explicitly; it has no bracketing.) -/
def IsRegular (u : List Letter) : Prop :=
  u ≠ [] ∧ ∀ u₁ u₂ : List Letter, u₁ ≠ [] → u₂ ≠ [] → u = u₁ ++ u₂ → CohnLex (u₂ ++ u₁) u

/-- Cohn's regular words are the Lyndon words for the dual letter order. -/
theorem isRegular_iff_isLyndon {u : List Letter} : IsRegular u ↔ IsLyndon u := by
  refine and_congr Iff.rfl (forall₂_congr fun u₁ u₂ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_)
  constructor
  · intro h h'
    exact (cohnLex_iff_lt_of_length_eq (by simp [← h', Nat.add_comm])).1 (h h'.symm)
  · intro h h'
    exact (cohnLex_iff_lt_of_length_eq (by simp [h', Nat.add_comm])).2 (h h'.symm)

theorem isRegular_singleton (x : Letter) : IsRegular [x] :=
  isRegular_iff_isLyndon.2 (isLyndon_singleton x)

/-- A regular word, i.e. an index of a basic product. -/
abbrev RegWord : Type := {u : List Letter // IsRegular u}

/-! ### Basic bracketings -/

/-- Cohn's (Širšov's) **basic** bracketings, conditions (i)–(iii) of p. 544; the bracketing is an
element of the free magma on the letters. -/
def IsCohnBasic : FreeMagma Letter → Prop
  | .of _ => True
  | .mul s t => IsRegular (word s ++ word t) ∧ IsCohnBasic s ∧ IsCohnBasic t ∧
      ∀ s₁ s₂, s = s₁ * s₂ → CohnLE (word s₂) (word t)

theorem isCohnBasic_iff : ∀ {t : FreeMagma Letter}, IsCohnBasic t ↔ IsBasic t
  | .of _ => Iff.rfl
  | .mul s t => by
    change (IsRegular _ ∧ IsCohnBasic s ∧ IsCohnBasic t ∧ _) ↔
      (IsLyndon _ ∧ IsBasic s ∧ IsBasic t ∧ _)
    rw [isRegular_iff_isLyndon, isCohnBasic_iff (t := s), isCohnBasic_iff (t := t)]
    simp only [cohnLE_iff]

/-- The regular word of a basic bracketing. -/
theorem IsCohnBasic.isRegular {t : FreeMagma Letter} (h : IsCohnBasic t) : IsRegular (word t) :=
  isRegular_iff_isLyndon.2 (isCohnBasic_iff.1 h).isLyndon

/-- **Širšov's Lemma 1**: every regular word has exactly one basic bracketing. -/
theorem existsUnique_isCohnBasic {u : List Letter} (hu : IsRegular u) :
    ∃! t : FreeMagma Letter, IsCohnBasic t ∧ word t = u := by
  obtain ⟨t, ht, rfl⟩ := exists_isBasic_of_isLyndon (isRegular_iff_isLyndon.1 hu)
  exact ⟨t, ⟨isCohnBasic_iff.2 ht, rfl⟩, fun t' ⟨ht', hw⟩ =>
    (isCohnBasic_iff.1 ht').eq_of_word_eq ht hw⟩

namespace RegWord

/-- The basic bracketing `[u]` of a regular word `u`. -/
noncomputable def tree (u : RegWord) : FreeMagma Letter :=
  (existsUnique_isCohnBasic u.property).exists.choose

theorem isCohnBasic_tree (u : RegWord) : IsCohnBasic u.tree :=
  (existsUnique_isCohnBasic u.property).exists.choose_spec.1

@[simp] theorem word_tree (u : RegWord) : word u.tree = u.val :=
  (existsUnique_isCohnBasic u.property).exists.choose_spec.2

theorem eq_tree {u : RegWord} {t : FreeMagma Letter} (ht : IsCohnBasic t) (hw : word t = u.val) :
    t = u.tree :=
  (existsUnique_isCohnBasic u.property).unique ⟨ht, hw⟩ ⟨u.isCohnBasic_tree, u.word_tree⟩

/-- The regular word of a basic bracketing. -/
def ofBasic (t : FreeMagma Letter) (ht : IsCohnBasic t) : RegWord := ⟨word t, ht.isRegular⟩

theorem tree_ofBasic (t : FreeMagma Letter) (ht : IsCohnBasic t) : (ofBasic t ht).tree = t :=
  (eq_tree ht rfl).symm

theorem ext {u v : RegWord} (h : u.val = v.val) : u = v := Subtype.ext h

end RegWord

end DartLean.R_205.Grade
