module

public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.RingTheory.LaurentSeries
public import DartLean.Slop.Polynomial.RatFuncCountable

@[expose] public section

namespace DartLean

open PowerSeries

universe u

/-! # A power series transcendental over `k(x)`

Both `RING_000127` (Nagata's normal-but-not-analytically-normal ring) and `RING_000135`
(Stacks [02JE], catenary but not universally catenary) start from *a power series
`z = ∑ aᵢxⁱ ∈ k[[x]]` transcendental over `k(x)`*, and both build the "divided tails"
`z_j = x⁻ʲ(z − ∑_{i<j} aᵢxⁱ) = ∑_{i≥j} aᵢx^{i−j}`.  This file provides both.

Existence is a counting argument, not an explicit lacunary series: over a **countable** field
the elements of `k((x))` algebraic over `k(x)` form a countable set (`Algebraic.countable`),
while the `0/1` power series alone are indexed by `Set ℕ`.  So some power series with zero
constant term is transcendental. -/

/-- `∑_{i≥j} aᵢ x^{i−j}`, the `j`-th divided tail of `f = ∑ aᵢxⁱ`. -/
noncomputable def tail (j : ℕ) {k : Type u} [Semiring k] (f : k⟦X⟧) : k⟦X⟧ :=
  mk fun i => coeff (i + j) f

@[simp] theorem coeff_tail {k : Type u} [Semiring k] (j i : ℕ) (f : k⟦X⟧) :
    coeff i (tail j f) = coeff (i + j) f := by
  rw [tail, coeff_mk]

@[simp] theorem tail_zero {k : Type u} [Semiring k] (f : k⟦X⟧) : tail 0 f = f := by
  ext i; simp

/-- **The defining recursion of the divided tails**: `z_j = a_j + x·z_{j+1}`. -/
theorem tail_succ {k : Type u} [Semiring k] (j : ℕ) (f : k⟦X⟧) :
    tail j f = C (coeff j f) + X * tail (j + 1) f := by
  ext i
  cases i with
  | zero => simp
  | succ n =>
    have hj : n + 1 + j = n + (j + 1) := by omega
    simp [coeff_succ_X_mul, hj]

section Existence

open scoped LaurentSeries RatFunc

variable (k : Type u) [Field k] [Countable k]

open scoped Classical in
/-- The `0/1` power series attached to a set of naturals, with zero constant term. -/
noncomputable def boolSeries (s : Set ℕ) : k⟦X⟧ :=
  mk fun i => if i ≠ 0 ∧ i - 1 ∈ s then 1 else 0

open scoped Classical in
omit [Countable k] in
theorem coeff_boolSeries_succ (s : Set ℕ) (n : ℕ) :
    coeff (n + 1) (boolSeries k s) = if n ∈ s then 1 else 0 := by
  rw [boolSeries, coeff_mk]
  simp

omit [Countable k] in
theorem coeff_zero_boolSeries (s : Set ℕ) : coeff 0 (boolSeries k s) = 0 := by
  rw [boolSeries, coeff_mk]; simp

omit [Countable k] in
theorem boolSeries_injective : Function.Injective (boolSeries k) := by
  classical
  intro s t hst
  ext n
  have h := congrArg (fun f => coeff (n + 1) f) hst
  simp only [coeff_boolSeries_succ] at h
  constructor
  · intro hs
    by_contra ht
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_right_of_eq_false _ _ (eq_false ht)] at h
    exact one_ne_zero h
  · intro ht
    by_contra hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true ht)] at h
    exact zero_ne_one h

/-- **Over a countable field, some power series with zero constant term is transcendental over
`k(x)`.** -/
theorem exists_transcendental_powerSeries :
    ∃ z : k⟦X⟧, coeff 0 z = 0 ∧
      Transcendental (RatFunc k) (HahnSeries.ofPowerSeries ℤ k z) := by
  classical
  have := countable_ratFunc (K := k)
  by_contra hcon
  push Not at hcon
  have halg : ∀ s : Set ℕ,
      HahnSeries.ofPowerSeries ℤ k (boolSeries k s) ∈
        {x : k⸨X⸩ | IsAlgebraic (RatFunc k) x} := by
    intro s
    have h := hcon _ (coeff_zero_boolSeries k s)
    rwa [Transcendental, not_not] at h
  have hcount : Set.Countable {x : k⸨X⸩ | IsAlgebraic (RatFunc k) x} :=
    Algebraic.countable (RatFunc k) k⸨X⸩
  have : Countable {x : k⸨X⸩ | IsAlgebraic (RatFunc k) x} := hcount.to_subtype
  have hinj : Function.Injective
      (fun s : Set ℕ => (⟨_, halg s⟩ : {x : k⸨X⸩ | IsAlgebraic (RatFunc k) x})) := by
    intro s t hst
    refine boolSeries_injective k ?_
    have h := congrArg Subtype.val hst
    exact HahnSeries.ofPowerSeries_injective (by simpa using h)
  have hcs : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := (countable_iff_exists_injective (Set ℕ)).mp hcs
  exact Function.cantor_injective f hf

end Existence

end DartLean
