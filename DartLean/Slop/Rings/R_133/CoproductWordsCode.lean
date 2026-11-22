module

public import DartLean.Slop.FreeAlgebra.CoproductWords
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.SetTheory.Ordinal.Arithmetic

@[expose] public section

/-! # A well-ordered, length-first code on coproduct monomials over any alphabet

`CoprodWords.ordCode α f`: for an injection `f` of the letters into the ordinals, the monomial
`(x₁ ⋯ xₙ, i)` is coded by `(n, colex word)` in `ℕ ×ₗ Colex (ℕ →₀ Ordinal)`, where the word puts
`f xⱼ + 1` at position `n + 1 - j` and the end index at position `0`.  This code is injective,
length-first and compatible with prepending a letter, and its codomain is well-founded — the data
`Bergman.StrO` needs, with no countability assumption on the alphabet.
-/

namespace DartLean

namespace CoprodWords

universe v

section

variable {ι Λ X : Type*} (α : Alph ι Λ X) [Fintype ι] (f : X → Ordinal.{v})

/-- The colex encoding of a word: letter `j` (from the left) of a word of length `n` sits at
position `n - j`, shifted by `+1`. -/
noncomputable def encW : List X → ℕ →₀ Ordinal.{v}
  | [] => 0
  | x :: w => Finsupp.single (w.length + 1) (f x + 1) + encW w

theorem encW_cons_apply (x : X) (w : List X) (m : ℕ) :
    encW f (x :: w) m = if m = w.length + 1 then f x + 1 else encW f w m := by
  simp only [encW, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · subst h2; rw [eq_comm] at h1; simp [encW_eq_zero_of_lt]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp
where
  encW_eq_zero_of_lt : ∀ (w : List X) (m : ℕ), w.length < m → encW f w m = 0 := by
    intro w
    induction w with
    | nil => intro m _; rfl
    | cons y w ih =>
        intro m hm
        simp only [encW, Finsupp.add_apply, Finsupp.single_apply, List.length_cons] at hm ⊢
        rw [ite_eq_right (by omega), ih m (by omega), add_zero]

theorem encW_apply_of_lt (w : List X) (m : ℕ) (hm : w.length < m) : encW f w m = 0 :=
  encW_cons_apply.encW_eq_zero_of_lt f w m hm

theorem encW_zero (w : List X) : encW f w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [encW_cons_apply, ite_eq_right (by omega), ih]

theorem encW_injective (hf : Function.Injective f) :
    ∀ {w w' : List X}, w.length = w'.length → encW f w = encW f w' → w = w'
  | [], [], _, _ => rfl
  | x :: w, y :: w', hl, h => by
      simp only [List.length_cons, add_left_inj] at hl
      have hx := DFunLike.congr_fun h (w.length + 1)
      rw [encW_cons_apply, encW_cons_apply, ite_eq_left rfl, ite_eq_left (by omega)] at hx
      have hxy : x = y := hf (by
        rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at hx
        exact Order.succ_injective hx)
      have hw : encW f w = encW f w' := by
        ext m
        have := DFunLike.congr_fun h m
        rw [encW_cons_apply, encW_cons_apply] at this
        by_cases hm : m = w.length + 1
        · rw [encW_apply_of_lt f w m (by omega), encW_apply_of_lt f w' m (by omega)]
        · rwa [ite_eq_right hm, ite_eq_right (by omega)] at this
      rw [hxy, encW_injective hf hl hw]

/-- The colex encoding of a monomial. -/
noncomputable def encM (u : α.Mono) : ℕ →₀ Ordinal.{v} :=
  encW f u.val.1 + Finsupp.single 0 (((Fintype.equivFin ι u.val.2 : ℕ) : Ordinal) + 1)

theorem encM_apply (u : α.Mono) (m : ℕ) :
    encM α f u m = if m = 0 then ((Fintype.equivFin ι u.val.2 : ℕ) : Ordinal) + 1
      else encW f u.val.1 m := by
  simp only [encM, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · subst h2; simp [encW_zero]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **The code.** -/
noncomputable def ordCode (u : α.Mono) : ℕ ×ₗ Colex (ℕ →₀ Ordinal.{v}) :=
  toLex (u.len, toColex (encM α f u))

theorem ordCode_injective (hf : Function.Injective f) : Function.Injective (ordCode α f) := by
  intro u v h
  simp only [ordCode, toLex_inj, Prod.mk.injEq, toColex_inj] at h
  obtain ⟨hl, he⟩ := h
  have hi : u.val.2 = v.val.2 := by
    have := DFunLike.congr_fun he 0
    rw [encM_apply, encM_apply, ite_eq_left rfl, ite_eq_left rfl] at this
    rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at this
    exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast Order.succ_injective this))
  have hw : encW f u.val.1 = encW f v.val.1 := by
    ext m
    by_cases hm : m = 0
    · subst hm; rw [encW_zero, encW_zero]
    · have := DFunLike.congr_fun he m
      rwa [encM_apply, encM_apply, ite_eq_right hm, ite_eq_right hm] at this
  exact Subtype.ext (Prod.ext (encW_injective f hf hl hw) hi)

theorem ordCode_len (u v : α.Mono) (h : u.len < v.len) : ordCode α f u < ordCode α f v := by
  simp only [ordCode, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem ordCode_cons (x : X) (u v : α.Mono) (h1 h2 h1' h2') (hl : u.len = v.len)
    (h : ordCode α f u < ordCode α f v) :
    ordCode α f (Alph.Mono.cons x u h1 h2) < ordCode α f (Alph.Mono.cons x v h1' h2') := by
  simp only [ordCode, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, hl, false_or, true_and]
    at h ⊢
  refine Or.inr ?_
  rw [Finsupp.Colex.lt_iff] at h ⊢
  obtain ⟨i, hj, hi⟩ := h
  simp only [ofColex_toColex] at hj hi ⊢
  have hcons : ∀ (w : α.Mono) h1 h2 (m : ℕ), w.len = v.len →
      encM α f (Alph.Mono.cons x w h1 h2) m =
        if m = v.len + 1 then f x + 1 else encM α f w m := by
    intro w h1 h2 m hw
    simp only [Alph.Mono.len] at hw
    rw [encM_apply, encM_apply]
    simp only [Alph.Mono.cons, encW_cons_apply, Alph.Mono.len]
    by_cases h0 : m = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, hw]
  have hzero : ∀ (w : α.Mono), w.len = v.len → encM α f w (v.len + 1) = 0 := by
    intro w hw
    simp only [Alph.Mono.len] at hw
    rw [encM_apply, ite_eq_right (by omega), encW_apply_of_lt f _ _ (by simp only [Alph.Mono.len]; omega)]
  have hiv : i ≠ v.len + 1 := by
    rintro rfl
    rw [hzero u hl, hzero v rfl] at hi
    exact lt_irrefl _ hi
  refine ⟨by simp only [Alph.Mono.cons, Alph.Mono.len, List.length_cons] at hl ⊢; omega,
    i, fun j hij => ?_, ?_⟩
  · rw [hcons u h1 h2 j hl, hcons v h1' h2' j rfl]
    split_ifs
    · rfl
    · exact hj j hij
  · rw [hcons u h1 h2 i hl, hcons v h1' h2' i rfl, ite_eq_right hiv, ite_eq_right hiv]
    exact hi

instance : WellFoundedLT (ℕ ×ₗ Colex (ℕ →₀ Ordinal.{v})) := inferInstance

end

end CoprodWords

end DartLean
