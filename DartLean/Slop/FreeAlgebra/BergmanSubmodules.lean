module

public import DartLean.Slop.FreeAlgebra.CoproductWords
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

/-! # Submodules of coproducts over `k^ι` (Bergman, left-ideal version)

G. M. Bergman, *Modules over coproducts of rings*, Trans. Amer. Math. Soc. **200** (1974) 1–32,
§§5, 7, 8 (with §9 for the base ring `R₀ = k^ι`), mirrored to *left* modules and specialised to
submodules of the ring itself (left ideals).

Setting (`Bergman.Str`): a `k`-algebra `T` with orthogonal idempotents `Eᵢ` (`Σ Eᵢ = 1`), letters
`lv x` from factors `fac x : Λ` with indices `src x`, `tgt x`, and the monomials
`lv x₁ ⋯ lv xₙ · Eᵢ` (`CoprodWords.Alph.Mono`) forming a `k`-basis; products of two letters of the
same factor lie in the span `gens l` of the `E`'s and the `l`-letters (which is then a subalgebra,
the factor `A_l`).  An injective, length-first `code` on monomials, compatible with prepending a
letter, orders monomials (leading terms).
-/

namespace DartLean

namespace Bergman

open CoprodWords

variable {ι Λ X : Type*} [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι]

/-- The span of the `E`'s and the `l`-letters. -/
def gensOf {k T : Type*} [Field k] [Ring T] [Algebra k T] (α : Alph ι Λ X) (E : ι → T)
    (lv : X → T) (l : Λ) : Submodule k T :=
  Submodule.span k (Set.range E ∪ lv '' {x | α.fac x = l})

/-- The coproduct structure on `T`. -/
structure StrO (α : Alph ι Λ X) (k T : Type*) (Ω : Type*) [Field k] [Ring T] [Algebra k T]
    [LinearOrder Ω] where
  /-- The idempotents of `R₀ = k^ι`. -/
  E : ι → T
  /-- The letters. -/
  lv : X → T
  /-- The monomial basis. -/
  bas : Module.Basis α.Mono k T
  bas_eq : ∀ u : α.Mono, bas u = (u.val.1.map lv).prod * E u.val.2
  E_mul_E : ∀ i j, E i * E j = if i = j then E i else 0
  E_mul_lv : ∀ i x, E i * lv x = if i = α.src x then lv x else 0
  lv_mul_E : ∀ x j, lv x * E j = if j = α.tgt x then lv x else 0
  sum_E : ∑ i, E i = 1
  lv_mul_lv : ∀ x y, α.fac x = α.fac y → lv x * lv y ∈ gensOf (k := k) α E lv (α.fac x)
  /-- Order on monomials. -/
  code : α.Mono → Ω
  code_inj : Function.Injective code
  code_len : ∀ u v : α.Mono, u.len < v.len → code u < code v
  code_cons : ∀ (x : X) (u v : α.Mono) h1 h2 h1' h2', u.len = v.len → code u < code v →
    code (Alph.Mono.cons x u h1 h2) < code (Alph.Mono.cons x v h1' h2')

/-- The original structure, with an `ℕ`-valued code. -/
abbrev Str (α : Alph ι Λ X) (k T : Type*) [Field k] [Ring T] [Algebra k T] := StrO α k T ℕ

namespace StrO

variable {α : Alph ι Λ X} {k T : Type*} [Field k] [Ring T] [Algebra k T] {Ω : Type*} [LinearOrder Ω]
  (S : StrO α k T Ω)

/-- `A_l`, as a submodule. -/
def gens (l : Λ) : Submodule k T := gensOf (k := k) α S.E S.lv l

/-- Support of an element. -/
noncomputable def supp (y : T) : Finset α.Mono := (S.bas.repr y).support

/-- The span of a set of monomials. -/
noncomputable def spanOf (s : Set α.Mono) : Submodule k T := Submodule.span k (S.bas '' s)

omit [DecidableEq Λ] [DecidableEq X] in
theorem mem_spanOf {s : Set α.Mono} {y : T} : y ∈ S.spanOf s ↔ ↑(S.supp y) ⊆ s :=
  S.bas.mem_span_image

omit [DecidableEq Λ] [DecidableEq X] in
theorem mem_spanOf_supp (y : T) : y ∈ S.spanOf ↑(S.supp y) := S.mem_spanOf.2 le_rfl

omit [DecidableEq Λ] [DecidableEq X] in
theorem spanOf_mono {s t : Set α.Mono} (h : s ⊆ t) : S.spanOf s ≤ S.spanOf t :=
  Submodule.span_mono (Set.image_mono h)

omit [DecidableEq Λ] [DecidableEq X] in
theorem bas_mem_spanOf {s : Set α.Mono} {u : α.Mono} (h : u ∈ s) : S.bas u ∈ S.spanOf s :=
  Submodule.subset_span ⟨u, h, rfl⟩

omit [DecidableEq Λ] [DecidableEq X] in
theorem mem_supp {y : T} {u : α.Mono} : u ∈ S.supp y ↔ S.bas.repr y u ≠ 0 :=
  Finsupp.mem_support_iff

/-! ### Multiplication rules -/

omit [DecidableEq Λ] [DecidableEq X] in
theorem bas_cons (x : X) (u : α.Mono) (h1 h2) :
    S.bas (Alph.Mono.cons x u h1 h2) = S.lv x * S.bas u := by
  rw [S.bas_eq, S.bas_eq]
  simp [Alph.Mono.cons, mul_assoc]

omit [DecidableEq Λ] [DecidableEq X] in
theorem E_mul_bas (j : ι) (u : α.Mono) :
    S.E j * S.bas u = if j = u.st then S.bas u else 0 := by
  obtain ⟨⟨w, i⟩, hv⟩ := u
  rw [S.bas_eq]
  cases w with
  | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul, S.E_mul_E]
      change _ = if j = i then _ else _
      split_ifs with h
      · subst h; rfl
      · rfl
  | cons x w =>
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, S.E_mul_lv]
      change _ = if j = α.src x then _ else _
      split_ifs <;> simp

omit [DecidableEq Λ] [DecidableEq X] in
theorem E_st_mul_bas (u : α.Mono) : S.E u.st * S.bas u = S.bas u := by
  rw [E_mul_bas]; simp

omit [DecidableEq Λ] [DecidableEq X] in
theorem lv_mul_bas_of_tgt_ne {x : X} {u : α.Mono} (h : α.tgt x ≠ u.st) :
    S.lv x * S.bas u = 0 := by
  rw [← S.E_st_mul_bas u, ← mul_assoc, S.lv_mul_E]
  simp [Ne.symm h]

omit [DecidableEq Λ] [DecidableEq X] in
omit [DecidableEq Λ] [DecidableEq X] in
/-- The first letter and the tail of a monomial starting with a letter. -/
theorem bas_of_cons {y : X} {w : List X} {i : ι} (h : α.Valid (y :: w) i) :
    S.bas ⟨(y :: w, i), h⟩ = S.lv y * S.bas ⟨(w, i), α.valid_of_cons h⟩ := by
  rw [S.bas_eq, S.bas_eq]
  simp [mul_assoc]

/-! ### Stripping and the factor actions -/

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] in
theorem strip_cons {l : Λ} (x : X) (hx : α.fac x = l) (u : α.Mono) (h1 h2) :
    (Alph.Mono.cons x u h1 h2).strip l = u := by
  simp [Alph.Mono.strip, Alph.Mono.cons, Alph.Mono.hd, hx, Alph.Mono.tail]

omit [DecidableEq Λ] [DecidableEq X] in
theorem gens_mul_mem {l : Λ} {a b : T} (ha : a ∈ S.gens l) (hb : b ∈ S.gens l) :
    a * b ∈ S.gens l := by
  have key : ∀ g ∈ Set.range S.E ∪ S.lv '' {x | α.fac x = l},
      ∀ g' ∈ Set.range S.E ∪ S.lv '' {x | α.fac x = l}, g * g' ∈ S.gens l := by
    have hE : ∀ i, S.E i ∈ S.gens l := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    have hlv : ∀ x, α.fac x = l → S.lv x ∈ S.gens l :=
      fun x hx => Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
    rintro g (⟨i, rfl⟩ | ⟨x, hx, rfl⟩) g' (⟨j, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [S.E_mul_E]; split_ifs; exacts [hE i, zero_mem _]
    · rw [S.E_mul_lv]; split_ifs; exacts [hlv y hy, zero_mem _]
    · rw [S.lv_mul_E]; split_ifs; exacts [hlv x hx, zero_mem _]
    · have := S.lv_mul_lv x y (hx.trans hy.symm)
      rwa [show α.fac x = l from hx] at this
  induction ha using Submodule.span_induction with
  | mem g hg =>
      induction hb using Submodule.span_induction with
      | mem g' hg' => exact key g hg g' hg'
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

omit [DecidableEq X] in
theorem gens_mul_bas_of_hd_ne {l : Λ} {a : T} (ha : a ∈ S.gens l) {u : α.Mono}
    (hu : u.hd ≠ some l) : a * S.bas u ∈ S.spanOf {w | w.strip l = u} := by
  induction ha using Submodule.span_induction with
  | mem g hg =>
      rcases hg with ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [S.E_mul_bas]
        split_ifs
        · exact S.bas_mem_spanOf (Alph.Mono.strip_of_hd_ne hu)
        · exact zero_mem _
      · by_cases ht : α.tgt x = u.st
        · have h2 : α.hd u.val.1 ≠ some (α.fac x) := by rw [show α.fac x = l from hx]; exact hu
          rw [← S.bas_cons x u ht h2]
          exact S.bas_mem_spanOf (strip_cons x hx u ht h2)
        · rw [S.lv_mul_bas_of_tgt_ne ht]; exact zero_mem _
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] [DecidableEq Λ] in
theorem hd_tail_ne {u : α.Mono} {l : Λ} (h : u.hd = some l) : u.tail.hd ≠ some l := by
  classical
  have := Alph.Mono.hd_strip_ne l u
  simpa [Alph.Mono.strip, h] using this

omit [DecidableEq X] in
theorem gens_mul_bas {l : Λ} {a : T} (ha : a ∈ S.gens l) (u : α.Mono) :
    a * S.bas u ∈ S.spanOf {w | w.strip l = u.strip l} := by
  by_cases hu : u.hd = some l
  · obtain ⟨⟨w, i⟩, hv⟩ := u
    cases w with
    | nil => simp [Alph.Mono.hd] at hu
    | cons y w =>
        have hy : α.fac y = l := by simpa [Alph.Mono.hd] using hu
        rw [S.bas_of_cons hv, ← mul_assoc]
        have hst : Alph.Mono.strip l (⟨(y :: w, i), hv⟩ : α.Mono) =
            (⟨(w, i), α.valid_of_cons hv⟩ : α.Mono) := by
          simp [Alph.Mono.strip, hu, Alph.Mono.tail]
        rw [hst]
        refine S.gens_mul_bas_of_hd_ne (S.gens_mul_mem ha
          (Submodule.subset_span (Or.inr ⟨y, hy, rfl⟩))) ?_
        have := hd_tail_ne hu
        simpa [Alph.Mono.tail] using this
  · rw [Alph.Mono.strip_of_hd_ne hu]; exact S.gens_mul_bas_of_hd_ne ha hu

/-- `A_μ` for `μ : Option Λ` (`none` = `R₀ = span E`). -/
def AO : Option Λ → Submodule k T
  | none => Submodule.span k (Set.range S.E)
  | some l => S.gens l

/-- Strip for `μ : Option Λ` (`none`: identity). -/
noncomputable def stripO : Option Λ → α.Mono → α.Mono
  | none, u => u
  | some l, u => u.strip l

omit [DecidableEq X] in
theorem AO_mul_bas (μ : Option Λ) {a : T} (ha : a ∈ S.AO μ) (u : α.Mono) :
    a * S.bas u ∈ S.spanOf {w | stripO μ w = stripO μ u} := by
  cases μ with
  | some l => exact S.gens_mul_bas ha u
  | none =>
      induction ha using Submodule.span_induction with
      | mem g hg =>
          obtain ⟨j, rfl⟩ := hg
          rw [S.E_mul_bas]
          split_ifs
          · exact S.bas_mem_spanOf rfl
          · exact zero_mem _
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
      | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

omit [DecidableEq X] in
theorem AO_mul_spanOf (μ : Option Λ) {a : T} (ha : a ∈ S.AO μ) {s : Set α.Mono} {y : T}
    (hy : y ∈ S.spanOf s) : a * y ∈ S.spanOf (stripO μ ⁻¹' (stripO μ '' s)) := by
  induction hy using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨u, hu, rfl⟩ := hg
      refine S.spanOf_mono (fun w hw => ?_) (S.AO_mul_bas μ ha u)
      exact ⟨u, hu, (show stripO μ w = stripO μ u from hw).symm⟩
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

omit [DecidableEq Λ] [DecidableEq X] in
theorem AO_mul_mem (μ : Option Λ) {a b : T} (ha : a ∈ S.AO μ) (hb : b ∈ S.AO μ) :
    a * b ∈ S.AO μ := by
  cases μ with
  | some l => exact S.gens_mul_mem ha hb
  | none =>
      induction ha using Submodule.span_induction with
      | mem g hg =>
          obtain ⟨i, rfl⟩ := hg
          induction hb using Submodule.span_induction with
          | mem g' hg' =>
              obtain ⟨j, rfl⟩ := hg'
              rw [S.E_mul_E]; split_ifs
              · exact Submodule.subset_span ⟨i, rfl⟩
              · exact zero_mem _
          | zero => simp
          | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
          | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
      | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

omit [DecidableEq Λ] [DecidableEq X] in
theorem E_mem_AO (μ : Option Λ) (i : ι) : S.E i ∈ S.AO μ := by
  cases μ with
  | none => exact Submodule.subset_span ⟨i, rfl⟩
  | some l => exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)

omit [DecidableEq Λ] [DecidableEq X] in
theorem one_mem_AO (μ : Option Λ) : (1 : T) ∈ S.AO μ := by
  rw [← S.sum_E]; exact Submodule.sum_mem _ fun i _ => S.E_mem_AO μ i

/-- `A_μ` as a subalgebra. -/
def alg (μ : Option Λ) : Subalgebra k T where
  carrier := S.AO μ
  mul_mem' := S.AO_mul_mem μ
  add_mem' := add_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c (S.one_mem_AO μ)

omit [DecidableEq Λ] [DecidableEq X] in
theorem mem_alg {μ : Option Λ} {a : T} : a ∈ S.alg μ ↔ a ∈ S.AO μ := Iff.rfl

/-! ### Degree, purity, leading terms -/

/-- Degree: the maximal length of a monomial in the support. -/
noncomputable def deg (y : T) : ℕ := (S.supp y).sup Alph.Mono.len

omit [DecidableEq Λ] [DecidableEq X] in
theorem len_le_deg {y : T} {u : α.Mono} (h : u ∈ S.supp y) : u.len ≤ S.deg y :=
  Finset.le_sup (f := Alph.Mono.len) h

/-- `y` is `l`-pure: every monomial of maximal length in its support starts with an `l`-letter. -/
def Pure (l : Λ) (y : T) : Prop := ∀ u ∈ S.supp y, u.len = S.deg y → u.hd = some l

/-- Purity for `μ : Option Λ` (`none`: zero, or not `l`-pure for any `l`). -/
def PureO : Option Λ → T → Prop
  | none, y => y = 0 ∨ ∀ l, ¬ S.Pure l y
  | some l, y => S.Pure l y

/-- Candidates for the `μ`-leading term. -/
noncomputable def cand : Option Λ → T → Finset α.Mono
  | none, y => S.supp y
  | some l, y => (S.supp y).filter fun u => u.len = S.deg y ∧ u.hd ≠ some l

/-- `u` is the `μ`-leading term of `y`. -/
def IsLead (μ : Option Λ) (y : T) (u : α.Mono) : Prop :=
  u ∈ S.cand μ y ∧ ∀ v ∈ S.cand μ y, S.code v ≤ S.code u

omit [DecidableEq X] in
theorem cand_subset (μ : Option Λ) (y : T) : S.cand μ y ⊆ S.supp y := by
  cases μ with
  | none => exact le_rfl
  | some l => exact Finset.filter_subset _ _

omit [DecidableEq X] in
theorem IsLead.mem_supp {μ : Option Λ} {y : T} {u : α.Mono} (h : S.IsLead μ y u) :
    u ∈ S.supp y := S.cand_subset μ y h.1

omit [DecidableEq X] in
theorem exists_isLead {μ : Option Λ} {y : T} (h : (S.cand μ y).Nonempty) :
    ∃ u, S.IsLead μ y u := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ S.code h
  exact ⟨u, hu, hmax⟩

omit [DecidableEq X] in
theorem cand_nonempty_of_not_pure {l : Λ} {y : T} (h : ¬ S.Pure l y) :
    (S.cand (some l) y).Nonempty := by
  simp only [Pure, not_forall] at h
  obtain ⟨u, hu, hlen, hhd⟩ := h
  exact ⟨u, Finset.mem_filter.2 ⟨hu, hlen, hhd⟩⟩

omit [DecidableEq Λ] [DecidableEq X] in
theorem len_le_of_code_le {u v : α.Mono} (h : S.code v ≤ S.code u) : v.len ≤ u.len := by
  by_contra h'
  exact absurd h (not_le.2 (S.code_len u v (not_le.1 h')))

omit [DecidableEq Λ] [DecidableEq X] in
theorem code_lt_of_le_of_ne {u v : α.Mono} (h : S.code v ≤ S.code u) (hne : v ≠ u) :
    S.code v < S.code u :=
  lt_of_le_of_ne h fun h' => hne (S.code_inj h')

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] in
theorem len_le_strip_add_one (l : Λ) (w : α.Mono) : w.len ≤ (w.strip l).len + 1 := by
  unfold Alph.Mono.strip
  split_ifs
  · simp only [Alph.Mono.len, Alph.Mono.tail, List.length_tail]
    omega
  · omega

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] in
theorem strip_len_of_hd {l : Λ} {w : α.Mono} (h : w.hd = some l) : (w.strip l).len + 1 = w.len := by
  obtain ⟨⟨v, i⟩, hv⟩ := w
  cases v with
  | nil => simp [Alph.Mono.hd] at h
  | cons x v => simp [Alph.Mono.strip, h, Alph.Mono.tail, Alph.Mono.len]

/-- `y` is `l`-pure with leading term `w` (and nonzero coefficient there). -/
def Good (l : Λ) (z : T) (w : α.Mono) : Prop :=
  S.bas.repr z w ≠ 0 ∧ w.hd = some l ∧
    ∀ v ∈ S.supp z, v ≠ w → S.code v < S.code w ∧ (v.len = w.len → v.hd = some l)

omit [DecidableEq Λ] [DecidableEq X] in
theorem Good.deg_eq {l : Λ} {z : T} {w : α.Mono} (h : S.Good l z w) : S.deg z = w.len := by
  refine le_antisymm (Finset.sup_le fun v hv => ?_) (S.len_le_deg (S.mem_supp.2 h.1))
  by_cases hvw : v = w
  · rw [hvw]
  · exact S.len_le_of_code_le (h.2.2 v hv hvw).1.le

omit [DecidableEq X] in
theorem Good.isLead {l : Λ} {z : T} {w : α.Mono} (h : S.Good l z w) {l' : Λ} (hl : l ≠ l') :
    S.IsLead (some l') z w := by
  refine ⟨Finset.mem_filter.2 ⟨S.mem_supp.2 h.1, h.deg_eq.symm, by rw [h.2.1]; simpa using hl⟩,
    fun v hv => ?_⟩
  by_cases hvw : v = w
  · rw [hvw]
  · exact (h.2.2 v (S.cand_subset _ _ hv) hvw).1.le

omit [DecidableEq X] in
theorem Good.isLead_none {l : Λ} {z : T} {w : α.Mono} (h : S.Good l z w) :
    S.IsLead none z w := by
  refine ⟨S.mem_supp.2 h.1, fun v hv => ?_⟩
  by_cases hvw : v = w
  · rw [hvw]
  · exact (h.2.2 v hv hvw).1.le

omit [DecidableEq Λ] [DecidableEq X] in
theorem Good.pure {l : Λ} {z : T} {w : α.Mono} (h : S.Good l z w) : S.Pure l z := by
  intro v hv hlen
  by_cases hvw : v = w
  · rw [hvw]; exact h.2.1
  · exact (h.2.2 v hv hvw).2 (hlen.trans h.deg_eq)

omit [DecidableEq Λ] [DecidableEq X] in
theorem Good.ne_zero {l : Λ} {z : T} {w : α.Mono} (h : S.Good l z w) : z ≠ 0 := by
  intro hz; apply h.1; simp [hz]

/-! ### Lemma 5.1 -/

omit [DecidableEq Λ] [DecidableEq X] in
theorem repr_sum_supp (y : T) : y = ∑ v ∈ S.supp y, S.bas.repr y v • S.bas v := by
  conv_lhs => rw [← S.bas.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

omit [DecidableEq X] in
theorem lemma51 (x : X) {y : T} {u : α.Mono} (hu : S.IsLead (some (α.fac x)) y u)
    (ht : α.tgt x = u.st) :
    ∃ h2, S.Good (α.fac x) (S.lv x * y) (Alph.Mono.cons x u ht h2) ∧
      S.bas.repr (S.lv x * y) (Alph.Mono.cons x u ht h2) = S.bas.repr y u := by
  classical
  have hu' := Finset.mem_filter.1 hu.1
  have h2 : α.hd u.val.1 ≠ some (α.fac x) := hu'.2.2
  refine ⟨h2, ?_⟩
  set ux := Alph.Mono.cons x u ht h2 with hux
  have hlen : ux.len = S.deg y + 1 := by
    simp [hux, Alph.Mono.cons, Alph.Mono.len, ← hu'.2.1]
  set G : Set α.Mono := {w | w.len ≤ S.deg y ∨
    (w.len = S.deg y + 1 ∧ w.hd = some (α.fac x) ∧ S.code w < S.code ux)} with hG
  have hrest : S.lv x * y - S.bas.repr y u • S.bas ux ∈ S.spanOf G := by
    have hy := S.repr_sum_supp y
    have heq : S.lv x * y = S.lv x * ∑ v ∈ S.supp y, S.bas.repr y v • S.bas v :=
      congrArg _ hy
    rw [heq, Finset.mul_sum, ← Finset.add_sum_erase _ _ hu.mem_supp, mul_smul_comm,
      ← S.bas_cons x u ht h2, ← hux, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun v hv => ?_
    obtain ⟨hvu, hv⟩ := Finset.mem_erase.1 hv
    rw [mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    by_cases hhd : v.hd = some (α.fac x)
    · refine S.spanOf_mono (fun w hw => Or.inl ?_)
        (S.gens_mul_bas (Submodule.subset_span (Or.inr ⟨x, rfl, rfl⟩)) v)
      have h1 := len_le_strip_add_one (α.fac x) w
      have h3 := strip_len_of_hd hhd
      rw [show w.strip (α.fac x) = v.strip (α.fac x) from hw] at h1
      have := S.len_le_deg hv
      omega
    · by_cases htv : α.tgt x = v.st
      · rw [← S.bas_cons x v htv hhd]
        refine S.bas_mem_spanOf ?_
        have hvl := S.len_le_deg hv
        rcases lt_or_eq_of_le hvl with hlt | heq
        · left; simp [Alph.Mono.cons, Alph.Mono.len] at hlt ⊢; omega
        · right
          refine ⟨by simp [Alph.Mono.cons, Alph.Mono.len] at heq ⊢; omega, rfl, ?_⟩
          have hvc : v ∈ S.cand (some (α.fac x)) y := Finset.mem_filter.2 ⟨hv, heq, hhd⟩
          refine S.code_cons x v u htv hhd ht h2 (heq.trans hu'.2.1.symm) ?_
          exact S.code_lt_of_le_of_ne (hu.2 v hvc) hvu
      · rw [S.lv_mul_bas_of_tgt_ne htv]; exact zero_mem _
  have hnot : ux ∉ G := by
    rintro (h | ⟨-, -, h⟩)
    · omega
    · exact lt_irrefl _ h
  have hcoef : S.bas.repr (S.lv x * y) ux = S.bas.repr y u := by
    have hz := (S.mem_spanOf.1 hrest)
    by_contra hne
    apply hnot
    apply hz
    simp [StrO.supp, sub_eq_zero, hne]
  refine ⟨⟨by rw [hcoef]; exact S.mem_supp.1 hu.mem_supp, by simp [hux, Alph.Mono.cons,
    Alph.Mono.hd], fun v hv hvne => ?_⟩, hcoef⟩
  have hvG : v ∈ G := by
    have hv' : v ∈ S.supp (S.lv x * y - S.bas.repr y u • S.bas ux) := by
      rw [S.mem_supp]
      simpa [Ne.symm hvne] using S.mem_supp.1 hv
    exact S.mem_spanOf.1 hrest hv'
  rcases hvG with h | ⟨h1, h2', h3⟩
  · refine ⟨S.code_len _ _ (by omega), fun h' => by omega⟩
  · exact ⟨h3, fun _ => h2'⟩

omit [DecidableEq X] in
/-- Lemma 5.1 iterated: prepending an alternating word `m` to an element whose
`(last letter of m)`-leading term is `key` gives leading term `m ++ key`. -/
theorem iter (q : T) (key : α.Mono) : ∀ (m : List X) (hm : m ≠ [])
    (hv : α.Valid (m ++ key.val.1) key.val.2),
    S.IsLead (some (α.fac (m.getLast hm))) q key →
    S.Good (α.fac (m.head hm)) ((m.map S.lv).prod * q) ⟨(m ++ key.val.1, key.val.2), hv⟩ ∧
      S.bas.repr ((m.map S.lv).prod * q) ⟨(m ++ key.val.1, key.val.2), hv⟩ = S.bas.repr q key
  | [], hm, _, _ => absurd rfl hm
  | [t], _, hv, hl => by
      have ht : α.tgt t = key.st := ((α.valid_cons).1 hv).2.1
      obtain ⟨_, hg, hc⟩ := S.lemma51 t hl ht
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact ⟨hg, hc⟩
  | t :: s :: m'', _, hv, hl => by
      have hv' := α.valid_of_cons hv
      obtain ⟨hg, hc⟩ := iter q key (s :: m'') (List.cons_ne_nil _ _) hv' (by
        simpa [List.getLast_cons] using hl)
      have hvc := (α.valid_cons).1 hv
      have hfac : α.fac s ≠ α.fac t := fun h => hvc.2.2 (by simp [List.cons_append, h])
      have hl' := StrO.Good.isLead S hg hfac
      obtain ⟨_, hg2, hc2⟩ := S.lemma51 t hl' hvc.2.1
      rw [show (List.map S.lv (t :: s :: m'')).prod * q =
        S.lv t * ((List.map S.lv (s :: m'')).prod * q) by simp [mul_assoc]]
      exact ⟨hg2, hc2.trans hc⟩

/-! ### μ-supports -/

/-- The `μ`-support: the image of the support under `stripO μ`. -/
noncomputable def suppO (μ : Option Λ) (y : T) : Finset α.Mono := (S.supp y).image (stripO μ)

theorem suppO_mul {μ : Option Λ} {a : T} (ha : a ∈ S.AO μ) (y : T) :
    S.suppO μ (a * y) ⊆ S.suppO μ y := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  have h := S.mem_spanOf.1 (S.AO_mul_spanOf μ ha (S.mem_spanOf_supp y)) hv
  obtain ⟨v', hv', he⟩ := h
  exact Finset.mem_image.2 ⟨v', hv', he⟩

omit [DecidableEq Λ] in
theorem supp_add (y z : T) : S.supp (y + z) ⊆ S.supp y ∪ S.supp z := by
  intro w hw
  rw [Finset.mem_union, S.mem_supp, S.mem_supp]
  rw [S.mem_supp, map_add, Finsupp.add_apply] at hw
  by_contra h
  push Not at h
  exact hw (by rw [h.1, h.2, add_zero])

omit [DecidableEq Λ] [DecidableEq X] in
theorem supp_smul (c : k) (y : T) : S.supp (c • y) ⊆ S.supp y := by
  intro w hw
  rw [S.mem_supp] at hw ⊢
  intro h; apply hw; simp [h]

omit [DecidableEq Λ] [DecidableEq X] in
theorem supp_neg (y : T) : S.supp (-y) = S.supp y := by
  ext w; simp [StrO.supp]

theorem suppO_add (μ : Option Λ) (y z : T) : S.suppO μ (y + z) ⊆ S.suppO μ y ∪ S.suppO μ z := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  rcases Finset.mem_union.1 (S.supp_add y z hv) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem suppO_smul (μ : Option Λ) (c : k) (y : T) : S.suppO μ (c • y) ⊆ S.suppO μ y :=
  Finset.image_subset_image (S.supp_smul c y)

theorem suppO_zero (μ : Option Λ) : S.suppO μ 0 = ∅ := by simp [suppO, StrO.supp]

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] in
theorem hd_stripO_ne {μ : Option Λ} {l : Λ} (h : μ = some l) (u : α.Mono) :
    (stripO μ u).hd ≠ some l := by
  subst h; exact Alph.Mono.hd_strip_ne l u

end StrO

/-! ### Colex comparison of finite sets -/

section Colex

variable {K : Type*} [LinearOrder K]

/-- Indicator of a finite set, as a finitely supported function. -/
noncomputable def ind (F : Finset K) : K →₀ ℕ := ∑ p ∈ F, Finsupp.single p 1

theorem ind_apply (F : Finset K) (j : K) : ind F j = if j ∈ F then 1 else 0 := by
  classical
  simp only [ind, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem ind_lt_ind {F G : Finset K} {a : K} (ha : a ∈ G) (haF : a ∉ F)
    (h : ∀ b ∈ F, b ∉ G → b < a) : toColex (ind F) < toColex (ind G) := by
  classical
  have hne : (symmDiff F G).Nonempty := ⟨a, Finset.mem_symmDiff.2 (Or.inr ⟨ha, haF⟩)⟩
  set i := (symmDiff F G).max' hne with hi
  have himem := (symmDiff F G).max'_mem hne
  have hai : a ≤ i := (symmDiff F G).le_max' a (Finset.mem_symmDiff.2 (Or.inr ⟨ha, haF⟩))
  have hiG : i ∈ G ∧ i ∉ F := by
    rcases Finset.mem_symmDiff.1 himem with ⟨hF, hG⟩ | hG
    · exact absurd (h i hF hG) (not_lt.2 hai)
    · exact hG
  rw [Finsupp.Colex.lt_iff]
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp only [ofColex_toColex, ind_apply]
    by_cases hjF : j ∈ F <;> by_cases hjG : j ∈ G <;> simp only [hjF, hjG, ↓reduceIte]
    · exact absurd ((symmDiff F G).le_max' j (Finset.mem_symmDiff.2 (Or.inl ⟨hjF, hjG⟩)))
        (not_le.2 hj)
    · exact absurd ((symmDiff F G).le_max' j (Finset.mem_symmDiff.2 (Or.inr ⟨hjG, hjF⟩)))
        (not_le.2 hj)
  · simp [ind_apply, hiG.1, hiG.2]

end Colex

namespace StrO

variable {α : Alph ι Λ X} {k T : Type*} [Field k] [Ring T] [Algebra k T] {Ω : Type*} [LinearOrder Ω]
  (S : StrO α k T Ω)

/-! ### The descent measure of Prop. 7.1 -/

/-- Interlaced key: `μ = none` at even, `μ = some _` at odd positions of each length. -/
def keyK (μ : Option Λ) (u : α.Mono) : ℕ ×ₗ Ω :=
  toLex (2 * u.len + (if μ.isSome then 1 else 0), S.code u)

omit [DecidableEq Λ] [DecidableEq X] in
theorem keyK_injective (μ : Option Λ) : Function.Injective (S.keyK μ) := by
  intro u v h
  simp only [keyK, toLex_inj, Prod.mk.injEq] at h
  exact S.code_inj h.2

/-- The measure of `(μ, y)`. -/
noncomputable def meas (μ : Option Λ) (y : T) : Colex (ℕ ×ₗ Ω →₀ ℕ) :=
  toColex (ind ((S.suppO μ y).image (S.keyK μ)))

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] in
theorem strip_len_le (l : Λ) (w : α.Mono) : (w.strip l).len ≤ w.len := by
  unfold Alph.Mono.strip
  split_ifs
  · simp [Alph.Mono.len, Alph.Mono.tail]
  · exact le_rfl

omit [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι] in
theorem hd_some_len_pos {l : Λ} {w : α.Mono} (h : w.hd = some l) : 0 < w.len := by
  obtain ⟨⟨v, i⟩, hv⟩ := w
  cases v with
  | nil => simp [Alph.Mono.hd] at h
  | cons x v => simp [Alph.Mono.len]

/-- An `l`-side measure below a `none`-side one. -/
theorem meas_some_lt_none {l : Λ} {x y : T} {d : ℕ}
    (hx : ∀ v ∈ S.supp x, v.len ≤ d ∧ (v.len = d → v.hd = some l))
    {u₀ : α.Mono} (hu₀ : u₀ ∈ S.supp y) (hlen : u₀.len = d) :
    S.meas (some l) x < S.meas none y := by
  refine ind_lt_ind (a := S.keyK none u₀) (Finset.mem_image_of_mem _
    (Finset.mem_image.2 ⟨u₀, hu₀, rfl⟩)) ?_ ?_
  · intro h
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
    simp [keyK] at hw
    omega
  · intro b hb _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have hsl : (v.strip l).len + 1 ≤ d := by
      obtain ⟨h1, h2⟩ := hx v hv
      rcases lt_or_eq_of_le h1 with h | h
      · have := strip_len_le l v; omega
      · have := strip_len_of_hd (h2 h); omega
    simp only [keyK, stripO, Option.isSome_some, Option.isSome_none, Prod.Lex.toLex_lt_toLex]
    left; simp; omega

/-- A `none`-side measure below an `l`-side one. -/
theorem meas_none_lt_some {l : Λ} {x y : T} {d : ℕ} (hx : ∀ v ∈ S.supp x, v.len ≤ d)
    {u₀ : α.Mono} (hu₀ : u₀ ∈ S.suppO (some l) y) (hlen : u₀.len = d) :
    S.meas none x < S.meas (some l) y := by
  refine ind_lt_ind (a := S.keyK (some l) u₀) (Finset.mem_image_of_mem _ hu₀) ?_ ?_
  · intro h
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
    simp [keyK] at hw
    omega
  · intro b hb _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have := hx v hv
    simp only [keyK, stripO, Option.isSome_some, Option.isSome_none, Prod.Lex.toLex_lt_toLex]
    left; simp; omega

/-! ### The reduction step of Prop. 7.1 -/

omit [DecidableEq X] in
theorem exists_head_mul (μ : Option Λ) {u w : α.Mono} (hw : stripO μ w = u) :
    ∃ h ∈ S.AO μ, S.bas w = h * S.bas u := by
  cases μ with
  | none =>
      simp only [stripO] at hw
      subst hw
      exact ⟨S.E w.st, S.E_mem_AO none _, (S.E_st_mul_bas w).symm⟩
  | some l =>
      simp only [stripO] at hw
      by_cases hd : w.hd = some l
      · obtain ⟨⟨v, i⟩, hv⟩ := w
        cases v with
        | nil => simp [Alph.Mono.hd] at hd
        | cons y v =>
            have hy : α.fac y = l := by simpa [Alph.Mono.hd] using hd
            have hst : Alph.Mono.strip l (⟨(y :: v, i), hv⟩ : α.Mono) =
                (⟨(v, i), α.valid_of_cons hv⟩ : α.Mono) := by
              simp [Alph.Mono.strip, hd, Alph.Mono.tail]
            rw [hst] at hw
            subst hw
            exact ⟨S.lv y, Submodule.subset_span (Or.inr ⟨y, hy, rfl⟩), S.bas_of_cons hv⟩
      · rw [Alph.Mono.strip_of_hd_ne hd] at hw
        subst hw
        exact ⟨S.E w.st, S.E_mem_AO _ _, (S.E_st_mul_bas w).symm⟩

omit [DecidableEq X] in
theorem exists_comp (μ : Option Λ) (u : α.Mono) (z : T) :
    ∃ a ∈ S.AO μ, z - a * S.bas u ∈ S.spanOf {w | stripO μ w ≠ u} := by
  have hz : z ∈ Submodule.span k (Set.range S.bas) := by rw [S.bas.span_eq]; trivial
  induction hz using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨w, rfl⟩ := hg
      by_cases hw : stripO μ w = u
      · obtain ⟨h, hh, he⟩ := S.exists_head_mul μ hw
        exact ⟨h, hh, by rw [he, sub_self]; exact zero_mem _⟩
      · exact ⟨0, zero_mem _, by rw [zero_mul, sub_zero]; exact S.bas_mem_spanOf hw⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, ha₁, h₁⟩ := h₁
      obtain ⟨a₂, ha₂, h₂⟩ := h₂
      refine ⟨a₁ + a₂, add_mem ha₁ ha₂, ?_⟩
      convert add_mem h₁ h₂ using 1; rw [add_mul]; abel
  | smul c z _ h =>
      obtain ⟨a, ha, h⟩ := h
      refine ⟨c • a, Submodule.smul_mem _ c ha, ?_⟩
      convert Submodule.smul_mem _ c h using 1
      rw [smul_sub, smul_mul_assoc]

omit [DecidableEq X] in
theorem IsLead.deg_eq {μ : Option Λ} {x : T} {u : α.Mono} (hl : S.IsLead μ x u) :
    u.len = S.deg x := by
  cases μ with
  | some l => exact (Finset.mem_filter.1 hl.1).2.1
  | none =>
      refine le_antisymm (S.len_le_deg hl.mem_supp) (Finset.sup_le fun v hv => ?_)
      exact S.len_le_of_code_le (hl.2 v hv)

omit [DecidableEq X] in
theorem IsLead.eq_of_stripO {μ : Option Λ} {x : T} {u : α.Mono} (hl : S.IsLead μ x u)
    {w : α.Mono} (hw : w ∈ S.supp x) (hs : stripO μ w = u) : w = u := by
  cases μ with
  | none => exact hs
  | some l =>
      simp only [stripO] at hs
      by_cases hd : w.hd = some l
      · have h1 := strip_len_of_hd hd
        have h2 := S.len_le_deg hw
        have h3 := IsLead.deg_eq S hl
        rw [hs] at h1
        omega
      · rwa [Alph.Mono.strip_of_hd_ne hd] at hs

omit [DecidableEq X] in
theorem keyK_stripO_lt {μ : Option Λ} {x : T} {u : α.Mono} (hl : S.IsLead μ x u) {v : α.Mono}
    (hv : v ∈ S.supp x) (hvu : v ≠ u) : S.keyK μ (stripO μ v) < S.keyK μ u := by
  have hdeg := IsLead.deg_eq S hl
  cases μ with
  | none =>
      have hc := S.code_lt_of_le_of_ne (hl.2 v hv) hvu
      have hle := S.len_le_of_code_le (hl.2 v hv)
      simp only [keyK, stripO, Prod.Lex.toLex_lt_toLex]
      rcases lt_or_eq_of_le hle with h | h
      · left; simp; omega
      · right; simp [h, hc]
  | some l =>
      have hvl := S.len_le_deg hv
      have hsl := strip_len_le l v
      simp only [keyK, stripO, Prod.Lex.toLex_lt_toLex]
      by_cases hlt : (v.strip l).len < u.len
      · left; simp; omega
      · right
        have heq : (v.strip l).len = u.len := by omega
        have hd : v.hd ≠ some l := by
          intro hd; have := strip_len_of_hd hd; omega
        rw [Alph.Mono.strip_of_hd_ne hd] at heq ⊢
        refine ⟨by simp [heq], ?_⟩
        have hvc : v ∈ S.cand (some l) x :=
          Finset.mem_filter.2 ⟨hv, by omega, hd⟩
        exact S.code_lt_of_le_of_ne (hl.2 v hvc) hvu

omit [DecidableEq ι] [DecidableEq X] [Fintype ι] in
theorem stripO_stripO (μ : Option Λ) (w : α.Mono) : stripO μ (stripO μ w) = stripO μ w := by
  cases μ with
  | none => rfl
  | some l => exact Alph.Mono.strip_of_hd_ne (Alph.Mono.hd_strip_ne l w)

theorem mem_suppO_iff {μ : Option Λ} {y : T} {u : α.Mono} :
    u ∈ S.suppO μ y ↔ ∃ w ∈ S.supp y, stripO μ w = u := by
  simp [suppO]

/-- Bergman's reduction step: subtracting a multiple of an element with `μ`-leading term `u`
removes `u` from the `μ`-support and lowers the measure. -/
theorem reduce {μ : Option Λ} {y x : T} {u : α.Mono} (hu : u ∈ S.suppO μ y)
    (hl : S.IsLead μ x u) : ∃ a ∈ S.AO μ, S.meas μ (y - a * x) < S.meas μ y := by
  obtain ⟨a₀, ha₀, hr⟩ := S.exists_comp μ u y
  have hu' : stripO μ u = u := by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hu
    exact stripO_stripO μ w
  set cx := S.bas.repr x u with hcx
  have hcx0 : cx ≠ 0 := S.mem_supp.1 hl.mem_supp
  set xr := x - cx • S.bas u with hxr
  refine ⟨cx⁻¹ • a₀, Submodule.smul_mem _ _ ha₀, ?_⟩
  have hdec : y - (cx⁻¹ • a₀) * x = (y - a₀ * S.bas u) - cx⁻¹ • (a₀ * xr) := by
    rw [hxr, mul_sub, mul_smul_comm, smul_sub, smul_smul, inv_mul_cancel₀ hcx0, one_smul,
      smul_mul_assoc]
    abel
  -- support of `y - a₀ bas u`
  have hP : ∀ w ∈ S.supp (y - a₀ * S.bas u), w ∈ S.supp y ∧ stripO μ w ≠ u := by
    intro w hw
    have h1 : stripO μ w ≠ u := S.mem_spanOf.1 hr hw
    refine ⟨?_, h1⟩
    have h2 := S.mem_spanOf.1 (S.AO_mul_bas μ ha₀ u)
    rw [S.mem_supp] at hw ⊢
    intro hy
    apply hw
    rw [map_sub, Finsupp.sub_apply, hy, zero_sub, neg_eq_zero]
    by_contra hne
    have h3 : stripO μ w = stripO μ u := h2 (S.mem_supp.2 hne)
    exact h1 (h3.trans hu')
  have hX : ∀ w ∈ S.supp xr, w ∈ S.supp x ∧ w ≠ u := by
    intro w hw
    rw [S.mem_supp, hxr, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      Module.Basis.repr_self] at hw
    by_cases hwu : w = u
    · subst hwu; simp [hcx] at hw
    · simp only [Finsupp.single_apply, Ne.symm hwu, ite_false, smul_zero, sub_zero] at hw
      exact ⟨S.mem_supp.2 hw, hwu⟩
  rw [hdec]
  refine ind_lt_ind (a := S.keyK μ u) (Finset.mem_image_of_mem _ hu) ?_ ?_
  · intro hmem
    obtain ⟨w', hw', he⟩ := Finset.mem_image.1 hmem
    rw [S.keyK_injective μ he] at hw'
    obtain ⟨w, hw, hs⟩ := S.mem_suppO_iff.1 hw'
    rcases Finset.mem_union.1 (S.supp_add _ _ (by rwa [sub_eq_add_neg] at hw)) with h | h
    · exact (hP w h).2 hs
    · rw [supp_neg] at h
      have := S.suppO_smul μ cx⁻¹ (a₀ * xr) (S.mem_suppO_iff.2 ⟨w, h, hs⟩)
      obtain ⟨v, hv, hvs⟩ := S.mem_suppO_iff.1 (S.suppO_mul ha₀ xr this)
      exact (hX v hv).2 (IsLead.eq_of_stripO S hl (hX v hv).1 hvs)
  · intro b hb hbG
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨w, hw, hs⟩ := S.mem_suppO_iff.1 hw'
    rcases Finset.mem_union.1 (S.supp_add _ _ (by rwa [sub_eq_add_neg] at hw)) with h | h
    · exact absurd (Finset.mem_image_of_mem _ (S.mem_suppO_iff.2 ⟨w, (hP w h).1, hs⟩)) hbG
    · rw [supp_neg] at h
      have := S.suppO_smul μ cx⁻¹ (a₀ * xr) (S.mem_suppO_iff.2 ⟨w, h, hs⟩)
      obtain ⟨v, hv, hvs⟩ := S.mem_suppO_iff.1 (S.suppO_mul ha₀ xr this)
      rw [← hvs]
      exact S.keyK_stripO_lt hl (hX v hv).1 (hX v hv).2

/-! ### Prop. 7.1: a well-positioned generating family -/

section Prop71

variable (L : Submodule T T)

/-- `X_μ`: the `μ`-leading terms of the non-`μ`-pure members of `L`. -/
def Xset (μ : Option Λ) : Set α.Mono := {u | ∃ x ∈ L, ¬ S.PureO μ x ∧ S.IsLead μ x u}

/-- `L_μ`: members of `L` whose `μ`-support avoids `X_μ`. -/
def Lsub (μ : Option Λ) : Submodule k T where
  carrier := {z | z ∈ L ∧ ∀ u ∈ S.suppO μ z, u ∉ S.Xset L μ}
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1, fun u hu => by
    rcases Finset.mem_union.1 (S.suppO_add μ a b hu) with h | h
    exacts [ha.2 u h, hb.2 u h]⟩
  zero_mem' := ⟨L.zero_mem, fun u hu => by simp [S.suppO_zero] at hu⟩
  smul_mem' c z hz := ⟨L.smul_of_tower_mem c hz.1, fun u hu => hz.2 u (S.suppO_smul μ c z hu)⟩

theorem Lsub_le (μ : Option Λ) {z : T} (hz : z ∈ S.Lsub L μ) : z ∈ L := hz.1

theorem AO_mul_mem_Lsub {μ : Option Λ} {a z : T} (ha : a ∈ S.AO μ) (hz : z ∈ S.Lsub L μ) :
    a * z ∈ S.Lsub L μ :=
  ⟨L.smul_mem a hz.1, fun u hu => hz.2 u (S.suppO_mul ha z hu)⟩

/-- The left ideal generated by the `L_μ`. -/
abbrev Msub : Submodule T T := Submodule.span T (⋃ μ, (S.Lsub L μ : Set T))

theorem Lsub_le_Msub (μ : Option Λ) {z : T} (hz : z ∈ S.Lsub L μ) : z ∈ S.Msub L :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨μ, hz⟩)

omit [DecidableEq Λ] [DecidableEq X] in
theorem exists_max_len {y : T} (hy : y ≠ 0) : ∃ u ∈ S.supp y, u.len = S.deg y := by
  have hne : (S.supp y).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    apply hy
    rw [S.repr_sum_supp y, h, Finset.sum_empty]
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ Alph.Mono.len hne
  exact ⟨u, hu, le_antisymm (S.len_le_deg hu) (Finset.sup_le hmax)⟩

/-- **Bergman, Prop. 7.1** (left version): the `L_μ` generate `L`. -/
theorem le_Msub [WellFoundedLT Ω] : L ≤ S.Msub L := by
  intro y₀ hy₀
  by_contra hy₀M
  let Bad : Set (Option Λ × T) := {p | p.2 ∈ L ∧ p.2 ∉ S.Msub L}
  have wf : WellFounded (InvImage (· < ·) fun p : Option Λ × T => S.meas p.1 p.2) :=
    InvImage.wf _ wellFounded_lt
  obtain ⟨⟨μ, y⟩, ⟨hyL, hyM⟩, hmin⟩ := wf.has_min Bad ⟨(none, y₀), hy₀, hy₀M⟩
  have hmin' : ∀ μ' y', y' ∈ L → y' ∉ S.Msub L → ¬ S.meas μ' y' < S.meas μ y :=
    fun μ' y' h1 h2 => hmin (μ', y') ⟨h1, h2⟩
  -- Step 1: `y` is `μ`-pure.
  have hpure : S.PureO μ y := by
    by_contra hnp
    cases μ with
    | none =>
        simp only [PureO, not_or, not_forall, not_not] at hnp
        obtain ⟨hy0, l, hl⟩ := hnp
        obtain ⟨u₀, hu₀, hlen⟩ := S.exists_max_len hy0
        exact hmin' (some l) y hyL hyM (S.meas_some_lt_none
          (fun v hv => ⟨S.len_le_deg hv, hl v hv⟩) hu₀ hlen)
    | some l =>
        obtain ⟨u₀, hu₀⟩ := S.cand_nonempty_of_not_pure hnp
        obtain ⟨hs, hlen, hd⟩ := Finset.mem_filter.1 hu₀
        have hu₀' : u₀ ∈ S.suppO (some l) y :=
          S.mem_suppO_iff.2 ⟨u₀, hs, Alph.Mono.strip_of_hd_ne hd⟩
        exact hmin' none y hyL hyM (S.meas_none_lt_some (fun v hv => S.len_le_deg hv) hu₀' hlen)
  -- Step 2: `y ∉ L_μ`, so its `μ`-support meets `X_μ`.
  have hnot : y ∉ S.Lsub L μ := fun h => hyM (S.Lsub_le_Msub L μ h)
  have : ¬ ∀ u ∈ S.suppO μ y, u ∉ S.Xset L μ := fun h => hnot ⟨hyL, h⟩
  push Not at this
  obtain ⟨u, hu, x, hxL, hxnp, hxl⟩ := this
  -- Step 3: `x ∈ M`.
  have hxM : x ∈ S.Msub L := by
    by_contra hxM
    cases μ with
    | none =>
        simp only [PureO, not_or, not_forall, not_not] at hxnp
        obtain ⟨-, l, hl⟩ := hxnp
        have hdeg := IsLead.deg_eq S hxl
        refine hmin' (some l) x hxL hxM (S.meas_some_lt_none (d := u.len) (fun v hv => ?_)
          (by simpa [suppO, stripO] using hu) rfl)
        exact ⟨S.len_le_of_code_le (hxl.2 v hv), fun h => hl v hv (h.trans hdeg)⟩
    | some l =>
        have hdeg := IsLead.deg_eq S hxl
        exact hmin' none x hxL hxM (S.meas_none_lt_some (d := u.len)
          (fun v hv => hdeg ▸ S.len_le_deg hv) hu rfl)
  -- Step 4: reduce.
  obtain ⟨a, ha, hlt⟩ := S.reduce hu hxl
  refine hmin' μ (y - a * x) (L.sub_mem hyL (L.smul_mem a hxL)) (fun h => hyM ?_) hlt
  have := (S.Msub L).add_mem h ((S.Msub L).smul_mem a hxM)
  rwa [smul_eq_mul, sub_add_cancel] at this

end Prop71

/-! ### Admissible prefixes and keys -/

/-- `pw w = lv w₁ ⋯ lv wₙ`. -/
def pw (w : List X) : T := (w.map S.lv).prod

/-- `w` is a valid chain of letters. -/
def Chain (w : List X) : Prop := ∀ t ∈ w.getLast?, α.Valid w (α.tgt t)

/-- `w` is a prefix admissible in front of `L_μ`: a chain whose last letter is not a `μ`-letter. -/
def Adm (μ : Option Λ) (w : List X) : Prop := Chain (α := α) w ∧ ∀ t ∈ w.getLast?, μ ≠ some (α.fac t)

omit [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι] in
theorem valid_append {v : List X} {i : ι} (hv : α.Valid v i) : ∀ (w : List X),
    (∀ t ∈ w.getLast?, α.Valid w (α.tgt t) ∧ α.tgt t = α.start v i ∧ α.hd v ≠ some (α.fac t)) →
    α.Valid (w ++ v) i
  | [], _ => hv
  | [x], h => by
      obtain ⟨-, h2, h3⟩ := h x (by simp)
      exact (α.valid_cons).2 ⟨hv, h2, h3⟩
  | x :: y :: w, h => by
      have hl : (x :: y :: w).getLast? = (y :: w).getLast? := by simp [List.getLast?_cons_cons]
      have ih := valid_append hv (y :: w) (fun t ht => by
        obtain ⟨h1, h2, h3⟩ := h t (by rw [hl]; exact ht)
        exact ⟨α.valid_of_cons h1, h2, h3⟩)
      obtain ⟨t, ht⟩ : ∃ t, (y :: w).getLast? = some t := ⟨_, List.getLast?_eq_getLast_of_ne_nil
        (List.cons_ne_nil _ _)⟩
      obtain ⟨h1, -, -⟩ := h t (by rw [hl, ht]; rfl)
      have hc := (α.valid_cons).1 h1
      refine (α.valid_cons).2 ⟨ih, ?_, ?_⟩
      · simpa using hc.2.1
      · simpa using hc.2.2

omit [DecidableEq Λ] [DecidableEq X] in
theorem repr_E_mul (j : ι) (z : T) (v : α.Mono) :
    S.bas.repr (S.E j * z) v = if j = v.st then S.bas.repr z v else 0 := by
  have h : (S.bas.coord v).comp (LinearMap.mulLeft k (S.E j)) =
      if j = v.st then S.bas.coord v else 0 := by
    refine S.bas.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.Basis.coord_apply]
    rw [S.E_mul_bas]
    by_cases hw : w = v
    · subst hw; split_ifs <;> simp
    · split_ifs <;> simp [hw]
  have := LinearMap.congr_fun h z
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.Basis.coord_apply] at this
  rw [this]
  split_ifs <;> simp

omit [DecidableEq Λ] [DecidableEq X] in
theorem st_of_mem_supp {j : ι} {z : T} (hz : S.E j * z = z) {v : α.Mono} (hv : v ∈ S.supp z) :
    v.st = j := by
  rw [S.mem_supp, ← hz, repr_E_mul] at hv
  by_contra h
  exact hv (by simp [Ne.symm h])

omit [DecidableEq Λ] [DecidableEq X] in
theorem pw_mul_E (w : List X) {t : X} (ht : w.getLast? = some t) :
    S.pw w * S.E (α.tgt t) = S.pw w := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' ++ [t] := by
    rw [List.getLast?_eq_some_iff] at ht; exact ht
  simp [pw, mul_assoc, S.lv_mul_E]

omit [DecidableEq Λ] [DecidableEq X] in
theorem pure_unique {l l' : Λ} {y : T} (h : S.Pure l y) (h' : S.Pure l' y) (hy : y ≠ 0) :
    l = l' := by
  obtain ⟨u, hu, hlen⟩ := S.exists_max_len hy
  have := (h u hu hlen).symm.trans (h' u hu hlen)
  exact Option.some_injective _ this

omit [DecidableEq X] in
theorem not_pure_of_mem_cand {l : Λ} {y u : _} (h : u ∈ S.cand (some l) y) : ¬ S.Pure l y := by
  obtain ⟨hs, hlen, hd⟩ := Finset.mem_filter.1 h
  exact fun hp => hd (hp u hs hlen)

omit [DecidableEq X] in
theorem exists_isLead_of_pureO {l : Λ} {y : T} (hp : S.PureO none y) (hy : y ≠ 0) :
    ∃ u, S.IsLead (some l) y u := by
  have : ¬ S.Pure l y := by
    rcases hp with h | h
    · exact absurd h hy
    · exact h l
  exact S.exists_isLead (S.cand_nonempty_of_not_pure this)

omit [DecidableEq Λ] [DecidableEq X] in
theorem exists_good {l : Λ} {y : T} (hp : S.Pure l y) (hy : y ≠ 0) : ∃ u, S.Good l y u := by
  classical
  obtain ⟨u, hu, hmax⟩ := S.exists_isLead (μ := none) (y := y) (by
    obtain ⟨v, hv, -⟩ := S.exists_max_len hy; exact ⟨v, hv⟩)
  have hdeg : u.len = S.deg y := IsLead.deg_eq S ⟨hu, hmax⟩
  refine ⟨u, S.mem_supp.1 hu, hp u hu hdeg, fun v hv hvu => ⟨S.code_lt_of_le_of_ne (hmax v hv) hvu,
    fun h => hp v hv (h.trans hdeg)⟩⟩

omit [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι] in
theorem valid_suffix {b : List X} {i : ι} : ∀ (a : List X), α.Valid (a ++ b) i → α.Valid b i
  | [], h => h
  | _ :: a, h => valid_suffix a (α.valid_of_cons h)

section Keys

variable (L : Submodule T T)

theorem pureO_of_mem_Lsub {μ : Option Λ} {z : T} (hz : z ∈ S.Lsub L μ) : S.PureO μ z := by
  by_contra hnp
  cases μ with
  | none =>
      have hz0 : z ≠ 0 := fun h => hnp (Or.inl h)
      obtain ⟨u, hu⟩ := S.exists_isLead (μ := none) (y := z) (by
        obtain ⟨v, hv, -⟩ := S.exists_max_len hz0; exact ⟨v, hv⟩)
      exact hz.2 u (S.mem_suppO_iff.2 ⟨u, hu.mem_supp, rfl⟩) ⟨z, hz.1, hnp, hu⟩
  | some l =>
      obtain ⟨u, hu⟩ := S.exists_isLead (S.cand_nonempty_of_not_pure hnp)
      have hd := (Finset.mem_filter.1 hu.1).2.2
      exact hz.2 u (S.mem_suppO_iff.2 ⟨u, hu.mem_supp, Alph.Mono.strip_of_hd_ne hd⟩)
        ⟨z, hz.1, hnp, hu⟩

/-- The key term of `ℓ ∈ L_μ` behind the prefix `w`. -/
def KeyOf (μ : Option Λ) (w : List X) (ℓ : T) (u : α.Mono) : Prop :=
  u ∈ S.supp ℓ ∧ (∀ l, μ = some l → S.Good l ℓ u) ∧ (w = [] → S.IsLead none ℓ u) ∧
    ∀ t ∈ w.getLast?, S.IsLead (some (α.fac t)) ℓ u

theorem exists_key {μ : Option Λ} {w : List X} {ℓ : T} (hadm : Adm (α := α) μ w)
    (hℓ : ℓ ∈ S.Lsub L μ) (hne : ℓ ≠ 0) : ∃ u, S.KeyOf μ w ℓ u := by
  have hp := S.pureO_of_mem_Lsub L hℓ
  cases μ with
  | some l =>
      obtain ⟨u, hu⟩ := S.exists_good (l := l) hp hne
      refine ⟨u, S.mem_supp.2 hu.1, fun l' hl' => ?_, fun _ => StrO.Good.isLead_none S hu,
        fun t ht => StrO.Good.isLead S hu (fun h => hadm.2 t ht (by rw [h]))⟩
      cases hl'; exact hu
  | none =>
      cases hw : w.getLast? with
      | none =>
          have : w = [] := List.getLast?_eq_none_iff.1 hw
          obtain ⟨u, hu⟩ := S.exists_isLead (μ := none) (y := ℓ) (by
            obtain ⟨v, hv, -⟩ := S.exists_max_len hne; exact ⟨v, hv⟩)
          exact ⟨u, hu.mem_supp, fun l h => absurd h (by simp), fun _ => hu,
            fun t ht => by rw [hw] at ht; simp at ht⟩
      | some t =>
          obtain ⟨u, hu⟩ := S.exists_isLead_of_pureO (l := α.fac t) hp hne
          refine ⟨u, hu.mem_supp, fun l h => absurd h (by simp), fun h => ?_, ?_⟩
          · subst h; simp at hw
          · intro t' ht'
            rw [hw] at ht'
            cases ht'
            exact hu

omit [DecidableEq X] in
theorem valid_key {μ : Option Λ} {w : List X} {ℓ : T} {u : α.Mono} (hadm : Adm (α := α) μ w)
    (hE : ∀ t ∈ w.getLast?, S.E (α.tgt t) * ℓ = ℓ) (hk : S.KeyOf μ w ℓ u) :
    α.Valid (w ++ u.val.1) u.val.2 := by
  refine valid_append u.property w fun t ht => ⟨hadm.1 t ht, ?_, ?_⟩
  · exact (S.st_of_mem_supp (hE t ht) hk.1).symm
  · exact (Finset.mem_filter.1 (hk.2.2.2 t ht).1).2.2

omit [DecidableEq X] in
theorem term_lead {μ : Option Λ} {w : List X} {ℓ : T} {u : α.Mono}
    (hk : S.KeyOf μ w ℓ u) (hv : α.Valid (w ++ u.val.1) u.val.2) :
    S.bas.repr (S.pw w * ℓ) ⟨(w ++ u.val.1, u.val.2), hv⟩ = S.bas.repr ℓ u ∧
      ∀ v ∈ S.supp (S.pw w * ℓ), S.code v ≤ S.code ⟨(w ++ u.val.1, u.val.2), hv⟩ := by
  cases w with
  | nil =>
      have hl := hk.2.2.1 rfl
      simp only [pw, List.map_nil, List.prod_nil, one_mul]
      exact ⟨rfl, fun v hv => hl.2 v hv⟩
  | cons x w =>
      have hne : x :: w ≠ [] := List.cons_ne_nil _ _
      have hl := hk.2.2.2 ((x :: w).getLast hne) (List.getLast?_eq_getLast_of_ne_nil hne ▸ rfl)
      obtain ⟨hg, hc⟩ := S.iter ℓ u (x :: w) hne hv hl
      refine ⟨hc, fun v hv' => ?_⟩
      by_cases hvv : v = ⟨(x :: w ++ u.val.1, u.val.2), hv⟩
      · rw [hvv]
      · exact (hg.2.2 v hv' hvv).1.le


omit [DecidableEq X] in
theorem mem_Xset_of_good {μ : Option Λ} {y : T} {u : α.Mono} (hy : y ∈ L) {l : Λ}
    (hg : S.Good l y u) (hμ : μ = none) : u ∈ S.Xset L μ := by
  subst hμ
  refine ⟨y, hy, ?_, StrO.Good.isLead_none S hg⟩
  rintro (h | h)
  · exact StrO.Good.ne_zero S hg h
  · exact h l (StrO.Good.pure S hg)

/-- Asymmetric half of Lemma 8.1: two admissible terms with the same leading monomial
coincide (when the first prefix is not longer). -/
theorem LT_inj_aux {μ μ' : Option Λ} {w w' : List X} {ℓ ℓ' : T} {u u' : α.Mono}
    (hadm' : Adm (α := α) μ' w') (hℓ : ℓ ∈ S.Lsub L μ) (hℓ' : ℓ' ∈ S.Lsub L μ')
    (hk : S.KeyOf μ w ℓ u) (hk' : S.KeyOf μ' w' ℓ' u')
    (hv' : α.Valid (w' ++ u'.val.1) u'.val.2)
    (heq : w ++ u.val.1 = w' ++ u'.val.1) (hi : u.val.2 = u'.val.2) (hlen : w.length ≤ w'.length) :
    μ = μ' ∧ w = w' := by
  obtain ⟨m, hw', hU⟩ : ∃ m, w' = w ++ m ∧ u.val.1 = m ++ u'.val.1 := by
    rcases List.append_eq_append_iff.1 heq with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · exact ⟨a', h1, h2⟩
    · have : c' = [] := by
        rw [h1, List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
  have hℓL := S.Lsub_le L μ hℓ
  have hℓ'L := S.Lsub_le L μ' hℓ'
  cases m with
  | nil =>
      simp only [List.append_nil] at hw' hU
      subst hw'
      have huu : u = u' := Subtype.ext (Prod.ext hU hi)
      subst huu
      refine ⟨?_, rfl⟩
      cases μ with
      | none =>
          cases μ' with
          | none => rfl
          | some l' =>
              exact absurd (S.mem_Xset_of_good L hℓ'L (hk'.2.1 l' rfl) rfl)
                (hℓ.2 u (S.mem_suppO_iff.2 ⟨u, hk.1, rfl⟩))
      | some l =>
          cases μ' with
          | none =>
              exact absurd (S.mem_Xset_of_good L hℓL (hk.2.1 l rfl) rfl)
                (hℓ'.2 u (S.mem_suppO_iff.2 ⟨u, hk'.1, rfl⟩))
          | some l' =>
              have h1 := (hk.2.1 l rfl).2.1
              have h2 := (hk'.2.1 l' rfl).2.1
              rw [h1] at h2
              cases h2; rfl
  | cons m₁ mt =>
      exfalso
      subst hw'
      set U' := u'.val.1
      set i := u'.val.2
      have hvm : α.Valid (m₁ :: mt ++ U') i := by
        have := valid_suffix (b := m₁ :: mt ++ U') w (by simpa [List.append_assoc] using hv')
        exact this
      have hmne : m₁ :: mt ≠ [] := List.cons_ne_nil _ _
      have hlast : (w ++ m₁ :: mt).getLast? = some ((m₁ :: mt).getLast hmne) := by
        rw [List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil hmne]; rfl
      have hl' := hk'.2.2.2 _ hlast
      obtain ⟨hg, -⟩ := S.iter ℓ' u' (m₁ :: mt) hmne hvm hl'
      have hyL : S.pw (m₁ :: mt) * ℓ' ∈ L := L.smul_mem _ hℓ'L
      have hu_eq : u = ⟨(m₁ :: mt ++ U', i), hvm⟩ := Subtype.ext (Prod.ext hU hi)
      cases μ with
      | none =>
          refine hℓ.2 u (S.mem_suppO_iff.2 ⟨u, hk.1, rfl⟩) ?_
          rw [hu_eq]
          exact S.mem_Xset_of_good L hyL hg rfl
      | some l =>
          have hgl := hk.2.1 l rfl
          have hm₁ : α.fac m₁ = l := by
            have := hgl.2.1
            rw [hu_eq] at this
            simpa [Alph.Mono.hd] using this
          have hvt : α.Valid (mt ++ U') i := α.valid_of_cons hvm
          set u'' : α.Mono := ⟨(mt ++ U', i), hvt⟩
          have hstrip : u.strip l = u'' := by
            rw [hu_eq]
            simp [Alph.Mono.strip, Alph.Mono.hd, hm₁, Alph.Mono.tail, u'']
          have hsupp : u'' ∈ S.suppO (some l) ℓ :=
            S.mem_suppO_iff.2 ⟨u, hk.1, hstrip⟩
          refine hℓ.2 u'' hsupp ?_
          cases mt with
          | nil =>
              have hlast' : (m₁ :: ([] : List X)).getLast hmne = m₁ := rfl
              rw [hlast', hm₁] at hl'
              have hu'' : u'' = u' := Subtype.ext rfl
              rw [hu'']
              exact ⟨ℓ', hℓ'L, S.not_pure_of_mem_cand hl'.1, hl'⟩
          | cons m₂ mt' =>
              have hmne' : m₂ :: mt' ≠ [] := List.cons_ne_nil _ _
              have hl2 : S.IsLead (some (α.fac ((m₂ :: mt').getLast hmne'))) ℓ' u' := by
                have : (m₁ :: m₂ :: mt').getLast hmne = (m₂ :: mt').getLast hmne' :=
                  List.getLast_cons _
                rw [this] at hl'; exact hl'
              obtain ⟨hg2, -⟩ := S.iter ℓ' u' (m₂ :: mt') hmne' hvt hl2
              have hfac : α.fac m₂ ≠ l := by
                have := ((α.valid_cons).1 hvm).2.2
                rw [← hm₁]; simpa [Alph.hd] using this
              have hlead := StrO.Good.isLead S hg2 hfac
              exact ⟨_, L.smul_mem _ hℓ'L, S.not_pure_of_mem_cand hlead.1, hlead⟩


theorem LT_inj {μ μ' : Option Λ} {w w' : List X} {ℓ ℓ' : T} {u u' : α.Mono}
    (hadm : Adm (α := α) μ w) (hadm' : Adm (α := α) μ' w') (hℓ : ℓ ∈ S.Lsub L μ)
    (hℓ' : ℓ' ∈ S.Lsub L μ') (hk : S.KeyOf μ w ℓ u) (hk' : S.KeyOf μ' w' ℓ' u')
    (hv : α.Valid (w ++ u.val.1) u.val.2) (hv' : α.Valid (w' ++ u'.val.1) u'.val.2)
    (heq : w ++ u.val.1 = w' ++ u'.val.1) (hi : u.val.2 = u'.val.2) : μ = μ' ∧ w = w' := by
  rcases le_total w.length w'.length with h | h
  · exact S.LT_inj_aux L hadm' hℓ hℓ' hk hk' hv' heq hi h
  · obtain ⟨h1, h2⟩ := S.LT_inj_aux L hadm hℓ' hℓ hk' hk hv heq.symm hi.symm h
    exact ⟨h1.symm, h2.symm⟩

/-- **Lemma 8.1** (direct-sum form): terms `pw w_p · ℓ_p` over distinct admissible pairs with
`ℓ_p ∈ L_{μ_p}` (normalised by the right index of `w_p`) summing to zero all vanish. -/
theorem sum_terms_eq_zero (F : Finset (Option Λ × List X)) (ℓ : Option Λ × List X → T)
    (hadm : ∀ p ∈ F, Adm (α := α) p.1 p.2) (hℓ : ∀ p ∈ F, ℓ p ∈ S.Lsub L p.1)
    (hE : ∀ p ∈ F, ∀ t ∈ p.2.getLast?, S.E (α.tgt t) * ℓ p = ℓ p)
    (hsum : ∑ p ∈ F, S.pw p.2 * ℓ p = 0) : ∀ p ∈ F, ℓ p = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, hp₀, hp₀ne⟩ := hcon
  classical
  set F' := F.filter fun p => ℓ p ≠ 0 with hF'
  have hkey : ∀ p ∈ F', ∃ u, S.KeyOf p.1 p.2 (ℓ p) u := fun p hp => by
    obtain ⟨hpF, hne⟩ := Finset.mem_filter.1 hp
    exact S.exists_key L (hadm p hpF) (hℓ p hpF) hne
  obtain ⟨u₀, -⟩ := hkey p₀ (Finset.mem_filter.2 ⟨hp₀, hp₀ne⟩)
  have : Nonempty α.Mono := ⟨u₀⟩
  have u₀' := u₀
  choose! u hu using hkey
  have hval : ∀ p ∈ F', α.Valid (p.2 ++ (u p).val.1) (u p).val.2 := fun p hp =>
    S.valid_key (hadm p (Finset.mem_filter.1 hp).1) (hE p (Finset.mem_filter.1 hp).1) (hu p hp)
  let cd : Option Λ × List X → Ω := fun p =>
    if h : α.Valid (p.2 ++ (u p).val.1) (u p).val.2 then S.code ⟨(p.2 ++ (u p).val.1, (u p).val.2), h⟩
    else S.code u₀'
  obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image F' cd ⟨p₀, Finset.mem_filter.2 ⟨hp₀, hp₀ne⟩⟩
  have hqF := (Finset.mem_filter.1 hq).1
  set LT : α.Mono := ⟨(q.2 ++ (u q).val.1, (u q).val.2), hval q hq⟩ with hLT
  have hcoord := congrArg (fun z => S.bas.repr z LT) hsum
  simp only [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    at hcoord
  rw [← Finset.add_sum_erase _ _ hqF] at hcoord
  have hrest : ∑ x ∈ F.erase q, S.bas.repr (S.pw x.2 * ℓ x) LT = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨hrq, hrF⟩ := Finset.mem_erase.1 hr
    by_cases hr0 : ℓ r = 0
    · simp [hr0]
    have hrF' : r ∈ F' := Finset.mem_filter.2 ⟨hrF, hr0⟩
    obtain ⟨-, hle⟩ := S.term_lead (hu r hrF') (hval r hrF')
    by_contra hne
    have hmem : LT ∈ S.supp (S.pw r.2 * ℓ r) := S.mem_supp.2 hne
    have h1 := hle LT hmem
    have h2 := hqmax r hrF'
    simp only [cd, hval r hrF', hval q hq, ↓reduceDIte] at h2
    have hc : S.code ⟨(r.2 ++ (u r).val.1, (u r).val.2), hval r hrF'⟩ = S.code LT := le_antisymm h2 h1
    have heq := Subtype.ext_iff.1 (S.code_inj hc)
    obtain ⟨h3, h4⟩ := S.LT_inj L (hadm r hrF) (hadm q hqF) (hℓ r hrF) (hℓ q hqF) (hu r hrF')
      (hu q hq) (hval r hrF') (hval q hq) (by have := congrArg Prod.fst heq; exact this)
      (by have := congrArg Prod.snd heq; exact this)
    exact hrq (Prod.ext h3 h4)
  rw [hrest, add_zero, (S.term_lead (hu q hq) (hval q hq)).1] at hcoord
  exact S.mem_supp.1 (hu q hq).1 hcoord


omit [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι] in
theorem valid_last : ∀ {w : List X} {i : ι} {t : X}, α.Valid w i → w.getLast? = some t →
    α.tgt t = i
  | [], _, _, _, h => by simp at h
  | [x], i, t, hv, h => by
      obtain rfl : x = t := by simpa using h
      simpa using ((α.valid_cons).1 hv).2.1
  | x :: y :: w, i, t, hv, h => by
      have h' : (y :: w).getLast? = some t := by simpa [List.getLast?_cons_cons] using h
      exact valid_last (α.valid_of_cons hv) h'

omit [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι] in
theorem valid_prefix {b : List X} {i : ι} (hb : b ≠ []) : ∀ (a : List X), α.Valid (a ++ b) i →
    ∀ t ∈ a.getLast?, α.Valid a (α.tgt t) ∧ α.tgt t = α.start b i ∧ α.hd b ≠ some (α.fac t)
  | [], _, t, ht => by simp at ht
  | [x], hv, t, ht => by
      obtain rfl : x = t := by simpa using ht
      have := (α.valid_cons).1 hv
      exact ⟨(α.valid_cons).2 ⟨trivial, rfl, by simp⟩, this.2.1, this.2.2⟩
  | x :: y :: a, hv, t, ht => by
      have ht' : t ∈ (y :: a).getLast? := by simpa [List.getLast?_cons_cons] using ht
      obtain ⟨h1, h2, h3⟩ := valid_prefix hb (y :: a) (α.valid_of_cons hv) t ht'
      have hc := (α.valid_cons).1 hv
      refine ⟨(α.valid_cons).2 ⟨h1, ?_, ?_⟩, h2, h3⟩
      · simpa using hc.2.1
      · simpa using hc.2.2

omit [DecidableEq ι] [DecidableEq Λ] [DecidableEq X] [Fintype ι] in
theorem chain_of_valid {w : List X} {i : ι} (hv : α.Valid w i) : Chain (α := α) w := by
  intro t ht
  rw [valid_last hv ht]; exact hv

omit [DecidableEq Λ] [DecidableEq X] in
theorem pw_append (a b : List X) : S.pw (a ++ b) = S.pw a * S.pw b := by
  simp [pw]

/-- Right decomposition of a monomial with respect to `A_μ`: `bas v = pw v' * a`. -/
noncomputable def rdec (μ : Option Λ) (v : α.Mono) : List X × T :=
  match v.val.1.getLast? with
  | some t => if μ = some (α.fac t) then (v.val.1.dropLast, S.lv t * S.E v.val.2)
      else (v.val.1, S.E v.val.2)
  | none => (v.val.1, S.E v.val.2)

omit [DecidableEq X] in
theorem rdec_spec (μ : Option Λ) (v : α.Mono) :
    S.bas v = S.pw (S.rdec μ v).1 * (S.rdec μ v).2 ∧ (S.rdec μ v).2 ∈ S.AO μ ∧
      Adm (α := α) μ (S.rdec μ v).1 ∧
      ∀ t ∈ (S.rdec μ v).1.getLast?, S.E (α.tgt t) * (S.rdec μ v).2 = (S.rdec μ v).2 := by
  obtain ⟨⟨w, i⟩, hv⟩ := v
  have hbas : S.bas ⟨(w, i), hv⟩ = S.pw w * S.E i := by rw [S.bas_eq]; rfl
  unfold rdec
  simp only
  cases hl : w.getLast? with
  | none =>
      have : w = [] := List.getLast?_eq_none_iff.1 hl
      subst this
      exact ⟨hbas, S.E_mem_AO μ i, ⟨fun t ht => by simp at ht, fun t ht => by simp at ht⟩,
        fun t ht => by simp at ht⟩
  | some t =>
      obtain ⟨w', rfl⟩ : ∃ w', w = w' ++ [t] := List.getLast?_eq_some_iff.1 hl
      have hti : α.tgt t = i := valid_last hv hl
      dsimp only
      split_ifs with hμ
      · simp only [List.dropLast_concat]
        refine ⟨by rw [hbas, pw_append]; simp [pw, mul_assoc], ?_, ⟨?_, ?_⟩, ?_⟩
        · rw [hμ]
          exact S.gens_mul_mem (Submodule.subset_span (Or.inr ⟨t, rfl, rfl⟩))
            (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
        · intro t' ht'
          exact (valid_prefix (List.cons_ne_nil _ _) w' hv t' ht').1
        · intro t' ht' h'
          have := (valid_prefix (List.cons_ne_nil _ _) w' hv t' ht').2.2
          rw [hμ] at h'
          exact this (by simp [Alph.hd, Option.some_injective _ h'])
        · intro t' ht'
          have := (valid_prefix (List.cons_ne_nil _ _) w' hv t' ht').2.1
          simp only [Alph.start_cons] at this
          rw [this, ← mul_assoc, S.E_mul_lv]; simp only [↓reduceIte]
      · refine ⟨hbas, S.E_mem_AO μ i, ⟨chain_of_valid hv, fun t' ht' h' => ?_⟩, fun t' ht' => ?_⟩
        · rw [hl] at ht'; cases ht'; exact hμ h'
        · rw [hl] at ht'; cases ht'
          rw [hti, S.E_mul_E]; simp only [↓reduceIte]


end Keys

/-! ### Prop. 8.2: the universal property of `Σ T·L_μ` -/

section UP

variable (L : Submodule T T)

/-- Valid representations `Σ_p pw(w_p) · D p`. -/
def RepOK (D : (Option Λ × List X) →₀ T) : Prop :=
  ∀ p ∈ D.support, Adm (α := α) p.1 p.2 ∧ D p ∈ S.Lsub L p.1 ∧
    ∀ t ∈ p.2.getLast?, S.E (α.tgt t) * D p = D p

/-- The value of a representation. -/
noncomputable def evR : ((Option Λ × List X) →₀ T) →+ T :=
  Finsupp.liftAddHom fun p => AddMonoidHom.mulLeft (S.pw p.2)

omit [DecidableEq Λ] [DecidableEq X] in
theorem evR_single (p : Option Λ × List X) (z : T) :
    S.evR (Finsupp.single p z) = S.pw p.2 * z := by
  simp [evR]

omit [DecidableEq Λ] [DecidableEq X] in
theorem evR_apply (D : (Option Λ × List X) →₀ T) :
    S.evR D = ∑ p ∈ D.support, S.pw p.2 * D p := by
  simp [evR, Finsupp.liftAddHom_apply, Finsupp.sum]

theorem repOK_zero : S.RepOK L 0 := by simp [RepOK]

theorem repOK_add {D₁ D₂ : (Option Λ × List X) →₀ T} (h₁ : S.RepOK L D₁)
    (h₂ : S.RepOK L D₂) : S.RepOK L (D₁ + D₂) := by
  classical
  intro p hp
  have hmem : p ∈ D₁.support ∪ D₂.support := Finsupp.support_add hp
  have key : ∀ D : (Option Λ × List X) →₀ T, S.RepOK L D →
      (D p ∈ S.Lsub L p.1 ∧ ∀ t ∈ p.2.getLast?, S.E (α.tgt t) * D p = D p) := by
    intro D hD
    by_cases hDp : p ∈ D.support
    · exact (hD p hDp).2
    · rw [Finsupp.notMem_support_iff.1 hDp]; exact ⟨zero_mem _, fun _ _ => mul_zero _⟩
  obtain ⟨a1, a2⟩ := key D₁ h₁
  obtain ⟨b1, b2⟩ := key D₂ h₂
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rcases Finset.mem_union.1 hmem with h | h
    exacts [(h₁ p h).1, (h₂ p h).1]
  · rw [Finsupp.add_apply]; exact add_mem a1 b1
  · rw [Finsupp.add_apply, mul_add, a2 t ht, b2 t ht]

theorem repOK_neg {D : (Option Λ × List X) →₀ T} (h : S.RepOK L D) : S.RepOK L (-D) := by
  intro p hp
  rw [Finsupp.support_neg] at hp
  obtain ⟨h1, h2, h3⟩ := h p hp
  refine ⟨h1, ?_, fun t ht => ?_⟩
  · rw [Finsupp.neg_apply]; exact neg_mem h2
  · rw [Finsupp.neg_apply, mul_neg, h3 t ht]

theorem repOK_single {p : Option Λ × List X} {z : T} (h1 : Adm (α := α) p.1 p.2)
    (h2 : z ∈ S.Lsub L p.1) (h3 : ∀ t ∈ p.2.getLast?, S.E (α.tgt t) * z = z) :
    S.RepOK L (Finsupp.single p z) := by
  classical
  intro q hq
  have := Finsupp.support_single_subset hq
  rw [Finset.mem_singleton] at this
  subst this
  rw [Finsupp.single_eq_same]
  exact ⟨h1, h2, h3⟩

theorem repOK_sum {ι' : Type*} (F : Finset ι') (D : ι' → (Option Λ × List X) →₀ T)
    (h : ∀ i ∈ F, S.RepOK L (D i)) : S.RepOK L (∑ i ∈ F, D i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using S.repOK_zero L
  | insert a F ha ih =>
      rw [Finset.sum_insert ha]
      exact S.repOK_add L (h a (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Uniqueness of representations (Lemma 8.1). -/
theorem eq_zero_of_evR {D : (Option Λ × List X) →₀ T} (hD : S.RepOK L D)
    (h : S.evR D = 0) : D = 0 := by
  have := S.sum_terms_eq_zero L D.support D (fun p hp => (hD p hp).1)
    (fun p hp => (hD p hp).2.1) (fun p hp => (hD p hp).2.2) (by rw [← S.evR_apply]; exact h)
  ext p
  by_contra hne
  exact hne (this p (Finsupp.mem_support_iff.2 hne))

theorem eq_of_evR_eq {D₁ D₂ : (Option Λ × List X) →₀ T} (h₁ : S.RepOK L D₁)
    (h₂ : S.RepOK L D₂) (h : S.evR D₁ = S.evR D₂) : D₁ = D₂ := by
  have := S.eq_zero_of_evR L (S.repOK_add L h₁ (S.repOK_neg L h₂))
    (by rw [map_add, map_neg, h, add_neg_cancel])
  rw [← sub_eq_zero, sub_eq_add_neg]; exact this

/-- `t · Σ pw(w_p) D p`, rewritten as a representation. -/
noncomputable def smulRep (t : T) (D : (Option Λ × List X) →₀ T) : (Option Λ × List X) →₀ T :=
  ∑ p ∈ D.support, ∑ v ∈ S.supp (t * S.pw p.2),
    Finsupp.single (p.1, (S.rdec p.1 v).1) (S.bas.repr (t * S.pw p.2) v • ((S.rdec p.1 v).2 * D p))

theorem repOK_smulRep (t : T) {D : (Option Λ × List X) →₀ T} (hD : S.RepOK L D) :
    S.RepOK L (S.smulRep t D) := by
  refine S.repOK_sum L _ _ fun p hp => S.repOK_sum L _ _ fun v _ => ?_
  obtain ⟨-, ha, hadm, hnorm⟩ := S.rdec_spec p.1 v
  refine S.repOK_single L hadm ?_ fun t' ht' => ?_
  · exact Submodule.smul_mem _ _ (S.AO_mul_mem_Lsub L ha (hD p hp).2.1)
  · rw [mul_smul_comm, ← mul_assoc, hnorm t' ht']

omit [DecidableEq X] in
theorem evR_smulRep (t : T) (D : (Option Λ × List X) →₀ T) :
    S.evR (S.smulRep t D) = t * S.evR D := by
  unfold smulRep
  rw [map_sum, S.evR_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  simp only [S.evR_single, mul_smul_comm, ← mul_assoc]
  have h : ∀ v, S.pw (S.rdec p.1 v).1 * (S.rdec p.1 v).2 = S.bas v :=
    fun v => (S.rdec_spec p.1 v).1.symm
  simp only [h, ← Finset.sum_mul, ← smul_mul_assoc]
  congr 1
  exact (S.repr_sum_supp _).symm

variable {N : Type*} [AddCommGroup N] [Module T N] (s : Option Λ → T →+ N)

/-- The value in `N` of a representation. -/
noncomputable def sgR : ((Option Λ × List X) →₀ T) →+ N :=
  Finsupp.liftAddHom fun p => (DistribSMul.toAddMonoidHom N (S.pw p.2)).comp (s p.1)

omit [DecidableEq Λ] [DecidableEq X] in
theorem sgR_single (p : Option Λ × List X) (z : T) :
    S.sgR s (Finsupp.single p z) = S.pw p.2 • s p.1 z := by
  simp [sgR]

omit [DecidableEq Λ] [DecidableEq X] in
theorem sgR_apply (D : (Option Λ × List X) →₀ T) :
    S.sgR s D = ∑ p ∈ D.support, S.pw p.2 • s p.1 (D p) := by
  simp [sgR, Finsupp.liftAddHom_apply, Finsupp.sum]

variable (hs : ∀ μ, ∀ a ∈ S.AO μ, ∀ ℓ ∈ S.Lsub L μ, s μ (a * ℓ) = a • s μ ℓ)
include hs

theorem sgR_smulRep (t : T) {D : (Option Λ × List X) →₀ T} (hD : S.RepOK L D) :
    S.sgR s (S.smulRep t D) = t • S.sgR s D := by
  unfold smulRep
  rw [map_sum, S.sgR_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [map_sum]
  simp only [S.sgR_single]
  have hterm : ∀ v, S.pw (S.rdec p.1 v).1 • s p.1
      (S.bas.repr (t * S.pw p.2) v • ((S.rdec p.1 v).2 * D p)) =
      (S.bas.repr (t * S.pw p.2) v • S.bas v) • s p.1 (D p) := by
    intro v
    obtain ⟨hb, ha, -, -⟩ := S.rdec_spec p.1 v
    rw [← smul_mul_assoc, hs p.1 _ (Submodule.smul_mem _ _ ha) _ (hD p hp).2.1, smul_smul, hb,
      ← smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  simp only [hterm, ← Finset.sum_smul]
  rw [← S.repr_sum_supp, smul_smul]


omit hs in
theorem exists_rep {m : T} (hm : m ∈ S.Msub L) : ∃ D, S.RepOK L D ∧ S.evR D = m := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 hx
      refine ⟨Finsupp.single (μ, []) x, S.repOK_single L ⟨fun t ht => by simp at ht,
        fun t ht => by simp at ht⟩ hμ (fun t ht => by simp at ht), ?_⟩
      simp [S.evR_single, pw]
  | zero => exact ⟨0, S.repOK_zero L, map_zero _⟩
  | add x y _ _ hx hy =>
      obtain ⟨D₁, h₁, e₁⟩ := hx
      obtain ⟨D₂, h₂, e₂⟩ := hy
      exact ⟨D₁ + D₂, S.repOK_add L h₁ h₂, by rw [map_add, e₁, e₂]⟩
  | smul t x _ hx =>
      obtain ⟨D, h, e⟩ := hx
      exact ⟨S.smulRep t D, S.repOK_smulRep L t h, by rw [S.evR_smulRep, e, smul_eq_mul]⟩

/-- The extension `σ : Σ T·L_μ → N` of the `s_μ`. -/
noncomputable def sigmaFun (m : S.Msub L) : N :=
  S.sgR s (Classical.choose (S.exists_rep L m.property))

omit hs in
theorem sigmaFun_rep {D : (Option Λ × List X) →₀ T} (hD : S.RepOK L D) (m : S.Msub L)
    (hm : S.evR D = m) : S.sigmaFun L s m = S.sgR s D := by
  have h := Classical.choose_spec (S.exists_rep L m.property)
  unfold sigmaFun
  rw [S.eq_of_evR_eq L h.1 hD (h.2.trans hm.symm)]

/-- **Bergman, Prop. 8.2** (universal property): `A_μ`-linear maps `L_μ → N` extend to a
`T`-linear map `Σ T·L_μ → N`. -/
noncomputable def sigma : S.Msub L →ₗ[T] N where
  toFun := S.sigmaFun L s
  map_add' m₁ m₂ := by
    obtain ⟨D₁, h₁, e₁⟩ := S.exists_rep L m₁.property
    obtain ⟨D₂, h₂, e₂⟩ := S.exists_rep L m₂.property
    rw [S.sigmaFun_rep L s h₁ m₁ e₁, S.sigmaFun_rep L s h₂ m₂ e₂,
      S.sigmaFun_rep L s (S.repOK_add L h₁ h₂) (m₁ + m₂) (by rw [map_add, e₁, e₂]; rfl), map_add]
  map_smul' t m := by
    obtain ⟨D, h, e⟩ := S.exists_rep L m.property
    rw [S.sigmaFun_rep L s h m e, S.sigmaFun_rep L s (S.repOK_smulRep L t h) (t • m)
      (by rw [S.evR_smulRep, e]; rfl), S.sgR_smulRep L s hs t h, RingHom.id_apply]

theorem sigma_apply_of_mem {μ : Option Λ} {ℓ : T} (hℓ : ℓ ∈ S.Lsub L μ) :
    S.sigma L s hs ⟨ℓ, S.Lsub_le_Msub L μ hℓ⟩ = s μ ℓ := by
  change S.sigmaFun L s _ = _
  rw [S.sigmaFun_rep L s (S.repOK_single L (p := (μ, [])) ⟨fun t ht => by simp at ht,
    fun t ht => by simp at ht⟩ hℓ (fun t ht => by simp at ht)) _ (by simp [S.evR_single, pw])]
  simp [S.sgR_single, pw]

end UP

/-! ### Hereditary consequence -/

section Projective

variable (L : Submodule T T)

theorem Msub_le : S.Msub L ≤ L :=
  Submodule.span_le.2 (Set.iUnion_subset fun _ _ hz => hz.1)

theorem Msub_eq [WellFoundedLT Ω] : S.Msub L = L := le_antisymm (S.Msub_le L) (S.le_Msub L)

/-- `L_μ` as a module over the factor `A_μ`. -/
def LsubA (μ : Option Λ) : Submodule (S.alg μ) T where
  carrier := S.Lsub L μ
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' g _ hz := S.AO_mul_mem_Lsub L g.property hz

/-- If every left `A_μ`-module is projective (e.g. all factors semisimple), every left ideal
of `T` is projective: Bergman, *Modules over coproducts of rings*, Cor. 2.5, left ideals. -/
theorem projective_of_factors (hproj : ∀ μ (P : Submodule (S.alg μ) T), Module.Projective (S.alg μ) P) :
    Module.Projective T (S.Msub L) := by
  set M := S.Msub L
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  -- for each factor, lift the inclusion `L_μ → M` through `f`
  have hlift : ∀ μ, ∃ s : T →+ (M →₀ T), (∀ a ∈ S.AO μ, ∀ ℓ ∈ S.Lsub L μ, s (a * ℓ) = a • s ℓ) ∧
      ∀ ℓ (hℓ : ℓ ∈ S.Lsub L μ), f (s ℓ) = ⟨ℓ, S.Lsub_le_Msub L μ hℓ⟩ := by
    intro μ
    have := hproj μ (S.LsubA L μ)
    let g : S.LsubA L μ →ₗ[S.alg μ] M :=
      { toFun := fun z => ⟨z.val, S.Lsub_le_Msub L μ z.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨h', hh'⟩ := Module.projective_lifting_property (f.restrictScalars (S.alg μ)) g hf
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl (S.Lsub L μ)
    let π := Submodule.projectionOnto (S.Lsub L μ) q hq
    let s : T →+ (M →₀ T) :=
      { toFun := fun x => h' ⟨(π x).val, (π x).property⟩
        map_zero' := by simp only [map_zero]; exact h'.map_zero
        map_add' := fun x y => by
          rw [← map_add]; congr 1; ext; simp }
    have hsℓ : ∀ ℓ (hℓ : ℓ ∈ S.Lsub L μ), s ℓ = h' ⟨ℓ, hℓ⟩ := by
      intro ℓ hℓ
      change h' ⟨(π ℓ).val, (π ℓ).property⟩ = _
      congr 2
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨ℓ, hℓ⟩)
    refine ⟨s, fun a ha ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
    · rw [hsℓ _ (S.AO_mul_mem_Lsub L ha hℓ), hsℓ ℓ hℓ]
      have := h'.map_smul (⟨a, ha⟩ : S.alg μ) ⟨ℓ, hℓ⟩
      exact this
    · rw [hsℓ ℓ hℓ]
      have := LinearMap.congr_fun hh' ⟨ℓ, hℓ⟩
      exact this
  choose s hs hfs using hlift
  refine ⟨S.sigma L s hs, LinearMap.ext fun m => ?_⟩
  obtain ⟨x, hx⟩ := m
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 hx
      rw [S.sigma_apply_of_mem L s hs hμ, hfs μ x hμ]
  | zero =>
      change f (S.sigma L s hs 0) = 0
      simp
  | add x y hx hy ihx ihy =>
      change f (S.sigma L s hs (⟨x, hx⟩ + ⟨y, hy⟩)) = ⟨x, hx⟩ + ⟨y, hy⟩
      rw [map_add, map_add, ihx, ihy]
  | smul t x hx ihx =>
      change f (S.sigma L s hs (t • ⟨x, hx⟩)) = t • ⟨x, hx⟩
      rw [map_smul, map_smul, ihx]

omit [DecidableEq Λ] [DecidableEq X] in
/-- **Hereditary**: with semisimple factors, every left ideal of `T` is projective. -/
theorem projective_ideal [WellFoundedLT Ω] (hss : ∀ μ, IsSemisimpleRing (S.alg μ)) (L : Submodule T T) :
    Module.Projective T L := by
  classical
  have h := S.projective_of_factors L fun μ P => by
    have := hss μ; exact Module.projective_of_isSemisimpleRing _ _
  exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ (S.Msub_eq L))

end Projective

end StrO

end Bergman

end DartLean
