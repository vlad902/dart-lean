module

public import DartLean.Slop.Counterexamples.Issue204.BasicProducts
public import DartLean.Slop.Triangular.UnitriangularBasis

@[expose] public section

/-! # `R_205`, Cohn 1961 §6: the standard basis of `A`

Cohn p. 545: "Let `U` be the set of all basic products, then it follows as in the case of
commutators that the 'ascending' products (41) form a basis of `A`, which we shall call the
*standard basis*." Here (41) (p. 544) is `p = u₁u₂⋯u_r` with `uᵢ ∈ U`, `u₁ ≤ u₂ ≤ ⋯ ≤ u_r`,
`r = 0, 1, …` — repetitions allowed, `U` ordered through the regular words.

* `StdIdx`: ascending sequences of regular words (Cohn's order `CohnLE`), `stdMono F s` the
  corresponding product of twisted basic products.
* `isTriang_stdMono`: the leading word of `stdMono F s` is the concatenation `s.word`.
* `StdIdx.word_bijective`: concatenation is a bijection from ascending sequences of regular words
  onto all words (Chen–Fox–Lyndon, `DartLean/Slop/FreeAlgebra/Lyndon.lean`).
* **`stdBasis F : Basis StdIdx F (A F)`** with `stdBasis_apply : stdBasis F s = stdMono F s`, for
  any commutative ring `F` (unitriangularity, `DartLean/Slop/Triangular/UnitriangularBasis.lean`).
* `RegWord.cohnLE_a`: `a` is the first element of `U` (Cohn: "its first element is `a`").
-/

namespace DartLean.R_205.Grade

open DartLean.Lyndon DartLean.R_205

/-- Indices of Cohn's standard monomials: sequences `u₁, …, u_r` of regular words, ascending
(`u₁ ≤ u₂ ≤ ⋯ ≤ u_r`) in Cohn's order. -/
abbrev StdIdx : Type := {s : List RegWord // s.Pairwise fun u v => CohnLE u.val v.val}

namespace StdIdx

/-- The empty product. -/
def nil : StdIdx := ⟨[], List.Pairwise.nil⟩

/-- A single basic product. -/
def single (u : RegWord) : StdIdx := ⟨[u], List.pairwise_singleton _ _⟩

/-- The leading word of a standard monomial: the concatenation `u₁u₂⋯u_r`. -/
def word (s : StdIdx) : List Letter := (s.val.map Subtype.val).flatten

theorem ext {s t : StdIdx} (h : s.val = t.val) : s = t := Subtype.ext h

theorem isLyndon_of_mem (s : StdIdx) : ∀ y ∈ s.val.map Subtype.val, IsLyndon y := by
  intro y hy
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
  exact isRegular_iff_isLyndon.1 u.property

theorem pairwise_ge (s : StdIdx) : (s.val.map Subtype.val).Pairwise (· ≥ ·) :=
  List.pairwise_map.2 (s.property.imp fun h => cohnLE_iff.1 h)

/-- **Chen–Fox–Lyndon**, in Cohn's language: every word is uniquely `u₁u₂⋯u_r` with regular
`u₁ ≤ ⋯ ≤ u_r`. -/
theorem word_bijective : Function.Bijective word := by
  constructor
  · intro s t h
    have := lyndonFactorization_unique _ _ _ rfl s.isLyndon_of_mem s.pairwise_ge
      t.isLyndon_of_mem t.pairwise_ge h
    exact ext ((List.map_injective_iff.2 Subtype.val_injective) this)
  · intro w
    obtain ⟨l, hl, hp, rfl⟩ := exists_lyndonFactorization w
    let s : List RegWord := l.attach.map fun y => ⟨y.val, isRegular_iff_isLyndon.2 (hl y.val y.property)⟩
    have hs : s.map Subtype.val = l := by simp [s]
    refine ⟨⟨s, ?_⟩, by simp [word, hs]⟩
    have : (s.map Subtype.val).Pairwise (· ≥ ·) := hs ▸ hp
    exact (List.pairwise_map.1 this).imp fun h => cohnLE_iff.2 h

end StdIdx

variable (F : Type*) [CommRing F]

/-- Cohn's standard monomial `[u₁][u₂]⋯[u_r]`. -/
noncomputable def stdMono (s : StdIdx) : A F := (s.val.map (bp F)).prod

@[simp] theorem stdMono_nil : stdMono F StdIdx.nil = 1 := rfl

@[simp] theorem stdMono_single (u : RegWord) : stdMono F (StdIdx.single u) = bp F u := by
  simp [stdMono, StdIdx.single]

variable {F}

theorem isTriang_prod_bp : ∀ l : List RegWord,
    IsTriang ((l.map (bp F)).prod) (l.map Subtype.val).flatten
  | [] => isTriang_one
  | u :: l => (isTriang_bp u).mul (isTriang_prod_bp l)

theorem isTriang_stdMono (s : StdIdx) : IsTriang (stdMono F s) s.word := isTriang_prod_bp s.val

variable (F)

/-- **The standard basis** (Cohn 1961 p. 545): the ascending products of twisted basic products
form an `F`-basis of `A = F⟨a, b₀, b₁, …⟩`. -/
noncomputable def stdBasis : Module.Basis StdIdx F (A F) :=
  basisOfUnitriangular (wordBasis F) (fun w u => w.length = u.length ∧ u < w) (stdMono F)
    StdIdx.word (fun _ _ _ h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩) wellFounded_sameLength_gt
    StdIdx.word_bijective (fun s => (isTriang_stdMono s).1)
    (fun s _ hw hne => ⟨((isTriang_stdMono s).le hw).1,
      lt_of_le_of_ne ((isTriang_stdMono s).le hw).2 (Ne.symm hne)⟩)

@[simp] theorem stdBasis_apply (s : StdIdx) : stdBasis F s = stdMono F s :=
  basisOfUnitriangular_apply _ _ _ _ _ _ _ _ _ s

/-- `a` is the first element of `U` in Cohn's order. -/
theorem RegWord.cohnLE_a (u : RegWord) : CohnLE RegWord.a.val u.val := by
  rw [cohnLE_iff]
  obtain ⟨c, r, hcr⟩ := List.exists_cons_of_ne_nil u.property.1
  change u.val ≤ [Letter.a]
  rw [hcr]
  rcases lt_or_eq_of_le (Letter.le_a c) with h | rfl
  · exact (List.cons_lt_cons_iff.2 (Or.inl h)).le
  · rcases eq_or_ne r [] with rfl | hr
    · exact le_rfl
    · have hl := isRegular_iff_isLyndon.1 u.property
      rw [hcr] at hl
      obtain ⟨d, -, hd⟩ := hl.exists_gt_head hr
      exact absurd hd (not_lt_of_ge (Letter.le_a d))

end DartLean.R_205.Grade
