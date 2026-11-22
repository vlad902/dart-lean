module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-!
# Torsion and Nakayama at a completely prime ideal of a left duo ring

A noncommutative ring has no localization at a prime, so this file works with it directly. Fix a
completely prime two-sided ideal `P` (`x * y ∈ P → x ∈ P ∨ y ∈ P`) of a left duo ring, in the
elementwise form `∀ a x, ∃ y, a * x = y * a` (`T_422_duo_left_elem`).
* `IsTors P m` — some `s ∉ P` kills `m`; these elements form a submodule, and finitely many of them
  have a common annihilator outside `P` (`IsTors.common`).
* `nakayama` — Nakayama's lemma at `P`.

Used for `T_100404` (a one-sided duo ring is McCoy on both sides).
-/

universe u v

namespace DartLean.PrimeTorsion

variable {R : Type u} [Ring R]

section Torsion

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- `m` is `P`-torsion: some `s ∉ P` kills it. -/
def IsTors (P : Ideal R) (m : M) : Prop := ∃ s : R, s ∉ P ∧ s • m = 0

variable (hduo : ∀ a x : R, ∃ y : R, a * x = y * a) {P : Ideal R}
  (hP : ∀ x y : R, x * y ∈ P → x ∈ P ∨ y ∈ P)
include hduo hP

omit hduo hP in
theorem isTors_zero (hne : P ≠ ⊤) : IsTors P (0 : M) :=
  ⟨1, fun h => hne ((Ideal.eq_top_iff_one P).2 h), smul_zero _⟩

omit hP in
theorem IsTors.smul {m : M} (h : IsTors P m) (r : R) : IsTors P (r • m) := by
  obtain ⟨s, hs, hm⟩ := h
  obtain ⟨r', hr'⟩ := hduo s r
  exact ⟨s, hs, by rw [← mul_smul, hr', mul_smul, hm, smul_zero]⟩

theorem IsTors.add {m₁ m₂ : M} (h₁ : IsTors P m₁) (h₂ : IsTors P m₂) : IsTors P (m₁ + m₂) := by
  obtain ⟨s₁, hs₁, hm₁⟩ := h₁
  obtain ⟨s₂, hs₂, hm₂⟩ := h₂
  obtain ⟨y, hy⟩ := hduo s₂ s₁
  refine ⟨s₂ * s₁, fun h => (hP _ _ h).elim hs₂ hs₁, ?_⟩
  rw [smul_add, mul_smul, hm₁, smul_zero, zero_add, hy, mul_smul, hm₂, smul_zero]

omit hP in
theorem IsTors.neg {m : M} (h : IsTors P m) : IsTors P (-m) := by
  simpa using h.smul hduo (-1)

theorem IsTors.sum (hne : P ≠ ⊤) {ι : Type*} (s : Finset ι) (F : ι → M)
    (h : ∀ i ∈ s, IsTors P (F i)) : IsTors P (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTors_zero hne
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hduo hP
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit hduo in
/-- If `a ∉ P` and `a • m` is torsion, so is `m` (`P` completely prime). -/
theorem IsTors.of_smul {a : R} (ha : a ∉ P) {m : M} (h : IsTors P (a • m)) : IsTors P m := by
  obtain ⟨t, ht, htm⟩ := h
  exact ⟨t * a, fun h => (hP _ _ h).elim ht ha, by rw [mul_smul, htm]⟩

/-- Finitely many torsion elements have a common annihilator outside `P`. -/
theorem IsTors.common (hne : P ≠ ⊤) :
    ∀ {n : ℕ} (b : Fin n → M), (∀ l, IsTors P (b l)) → ∃ s : R, s ∉ P ∧ ∀ l, s • b l = 0 := by
  intro n
  induction n with
  | zero =>
    intro b _
    exact ⟨1, fun h => hne ((Ideal.eq_top_iff_one P).2 h), fun l => l.elim0⟩
  | succ n ih =>
    intro b hb
    obtain ⟨s, hs, hsb⟩ := ih (fun l => b l.castSucc) fun l => hb _
    obtain ⟨s', hs', hs'b⟩ := hb (Fin.last n)
    obtain ⟨y, hy⟩ := hduo s' s
    refine ⟨s' * s, fun h => (hP _ _ h).elim hs' hs, fun l => ?_⟩
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [hy, mul_smul, hs'b, smul_zero]
    · rw [mul_smul, hsb l, smul_zero]

end Torsion

/-- `M` generated (for the purposes of the hypothesis) by `b 0, …, b (n-1)`, `s ∉ P` and `s • b l ∈ P • M` for every `l`. Then some `u ∉ P` kills every `b l`. -/
theorem nakayama (hduo : ∀ a x : R, ∃ y : R, a * x = y * a)
    (P : Ideal R) [P.IsTwoSided] (hne : P ≠ ⊤) (hP : ∀ x y : R, x * y ∈ P → x ∈ P ∨ y ∈ P) :
    ∀ {n : ℕ} {M : Type v} [AddCommGroup M] [Module R M] (b : Fin n → M) (s : R), s ∉ P →
      (∀ l, ∃ p : Fin n → R, (∀ m, p m ∈ P) ∧ s • b l = ∑ m, p m • b m) →
      ∃ u : R, u ∉ P ∧ ∀ l, u • b l = 0 := by
  intro n
  induction n with
  | zero =>
    intro M _ _ b _ _ _
    exact ⟨1, fun h => hne ((Ideal.eq_top_iff_one P).2 h), fun l => l.elim0⟩
  | succ n ih =>
    intro M _ _ b s hs hb
    set L := Fin.last n
    set K := R ∙ b L
    -- induction hypothesis on `M ⧸ R ∙ b L`
    obtain ⟨u, huP, hu⟩ := ih (M := M ⧸ K) (fun l => K.mkQ (b l.castSucc)) s hs (fun l => by
      obtain ⟨p, hp, hpl⟩ := hb l.castSucc
      refine ⟨fun m => p m.castSucc, fun m => hp _, ?_⟩
      have hL : K.mkQ (b L) = 0 :=
        (Submodule.Quotient.mk_eq_zero K).2 (Submodule.mem_span_singleton_self _)
      rw [← map_smul, hpl, map_sum, Fin.sum_univ_castSucc]
      simp [L, hL])
    have hr : ∀ l : Fin n, ∃ r : R, r • b L = u • b l.castSucc := fun l =>
      Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero K).1 (by
        simpa [map_smul] using hu l))
    choose r hr using hr
    -- `u P ⊆ P u`
    obtain ⟨p, hp, hpL⟩ := hb L
    choose q hq using fun m => hduo u (p m)
    have hqP : ∀ m, q m ∈ P := fun m => by
      have h1 : q m * u ∈ P := by rw [← hq m]; exact P.mul_mem_left _ (hp m)
      exact (hP _ _ h1).resolve_right huP
    set p' := ∑ m : Fin n, q m.castSucc * r m + q L * u with hp'
    have hp'P : p' ∈ P :=
      P.add_mem (Submodule.sum_mem _ fun m _ => Ideal.mul_mem_right _ _ (hqP _))
        (Ideal.mul_mem_right _ _ (hqP _))
    have hus : (u * s) • b L = p' • b L := by
      rw [mul_smul, hpL, Finset.smul_sum]
      simp_rw [← mul_smul, hq, mul_smul]
      rw [Fin.sum_univ_castSucc, hp', add_smul, Finset.sum_smul]
      simp_rw [← hr, ← mul_smul]
      rfl
    set w := u * s - p'
    have hw : w • b L = 0 := by rw [sub_smul, hus, sub_self]
    have hwP : w ∉ P := fun h => by
      have : u * s ∈ P := by simpa [w] using P.add_mem h hp'P
      exact (hP _ _ this).elim huP hs
    refine ⟨w * u, fun h => (hP _ _ h).elim hwP huP, fun l => ?_⟩
    refine Fin.lastCases ?_ (fun l => ?_) l
    · obtain ⟨y, hy⟩ := hduo w u
      rw [hy, mul_smul, hw, smul_zero]
    · obtain ⟨y, hy⟩ := hduo w (r l)
      rw [mul_smul, ← hr, ← mul_smul, hy, mul_smul, hw, smul_zero]

end DartLean.PrimeTorsion
