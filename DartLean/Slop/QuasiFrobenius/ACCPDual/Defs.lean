module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-! # Left ACCP and right duality: shared elementwise vocabulary

Definitions used by the proof of `T_102089` (left ACCP and right dual imply left Kasch).
Right ideals of `R` are `Ideal Rᵐᵒᵖ`; `op y ∈ N` says `y` lies in the right ideal `N`.
-/

universe u

namespace DartLean

namespace ACCPDual

open MulOpposite

variable {R : Type u} [Ring R]

/-- `x R` is a minimal right ideal. -/
def RMin (x : R) : Prop := x ≠ 0 ∧ ∀ r : R, x * r ≠ 0 → ∃ s : R, x * r * s = x

/-- `R x` is a minimal left ideal. -/
def LMin (x : R) : Prop := x ≠ 0 ∧ ∀ r : R, r * x ≠ 0 → ∃ s : R, s * (r * x) = x

/-- Right duality, elementwise: every right ideal `B` equals `r(l(B))`. -/
def RightDual (R : Type u) [Ring R] : Prop :=
  ∀ (B : Ideal Rᵐᵒᵖ) (y : R), op y ∉ B → ∃ a : R, (∀ b ∈ B, a * b.unop = 0) ∧ a * y ≠ 0

/-- `R x ≅ R (s y)` for a nonzero `s y ∈ R y`, via `r x ↦ r s y`. -/
def LIso (x y : R) : Prop := ∃ s : R, s * y ≠ 0 ∧ ∀ r : R, r * x = 0 ↔ r * (s * y) = 0

/-- `R/N₁ ≅ k R + N₂ ⊆ R/N₂` as right modules, via `1 ↦ k`; for maximal `N₁ N₂` this says that
the simple right modules `R/N₁` and `R/N₂` are isomorphic. -/
def RIsoMax (N₁ N₂ : Ideal Rᵐᵒᵖ) : Prop := ∃ k : R, ∀ r : R, op r ∈ N₁ ↔ op (k * r) ∈ N₂

/-- The annihilator of the left ideal `R x`: `{r | r R x = 0}`. -/
def annL (x : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | ∀ s : R, r * s * x = 0}
    (fun s => by simp)
    (fun ha hb s => by simp only [Set.mem_ofPred_eq] at *; rw [add_mul, add_mul, ha, hb, add_zero])
    (fun ha s => by simp only [Set.mem_ofPred_eq] at *; rw [neg_mul, neg_mul, ha, neg_zero])
    (fun {y r} hr s => by
      simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc y, mul_assoc y, hr, mul_zero])
    (fun {r y} hr s => by simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc r y, hr])

theorem mem_annL {x r : R} : r ∈ annL x ↔ ∀ s : R, r * s * x = 0 := by
  simp [annL, TwoSidedIdeal.mem_mk']

/-- The annihilator of the simple left module `R/T`: the largest two-sided ideal inside `T`. -/
def coreL (T : Ideal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | ∀ s : R, r * s ∈ T}
    (fun s => by simp)
    (fun ha hb s => by simp only [Set.mem_ofPred_eq] at *; rw [add_mul]; exact T.add_mem (ha s) (hb s))
    (fun ha s => by simp only [Set.mem_ofPred_eq] at *; rw [neg_mul]; exact T.neg_mem (ha s))
    (fun {y r} hr s => by
      simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc]; exact T.mul_mem_left y (hr s))
    (fun {r y} hr s => by simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc]; exact hr _)

theorem mem_coreL {T : Ideal R} {r : R} : r ∈ coreL T ↔ ∀ s : R, r * s ∈ T := by
  simp [coreL, TwoSidedIdeal.mem_mk']

/-- The annihilator of the right module `R/N`: `{r | R r ⊆ N}`. -/
def coreR (N : Ideal Rᵐᵒᵖ) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | ∀ s : R, op (s * r) ∈ N}
    (fun s => by simp)
    (fun ha hb s => by
      simp only [Set.mem_ofPred_eq] at *; rw [mul_add, op_add]; exact N.add_mem (ha s) (hb s))
    (fun ha s => by simp only [Set.mem_ofPred_eq] at *; rw [mul_neg, op_neg]; exact N.neg_mem (ha s))
    (fun {y r} hr s => by simp only [Set.mem_ofPred_eq] at *; rw [← mul_assoc]; exact hr _)
    (fun {r y} hr s => by
      simp only [Set.mem_ofPred_eq] at *; rw [← mul_assoc, op_mul]; exact N.mul_mem_left _ (hr s))

theorem mem_coreR {N : Ideal Rᵐᵒᵖ} {r : R} : r ∈ coreR N ↔ ∀ s : R, op (s * r) ∈ N := by
  simp [coreR, TwoSidedIdeal.mem_mk']

/-- A *good* element for the maximal right ideal `N`: `x R` is a minimal right ideal with
`r(x) = N`, left multiplication by `a` maps `R x` into `x R` and is nonzero on `x`, and every
nonzero `b x` is brought back into `x R` by some `a c`. -/
structure Good (N : Ideal Rᵐᵒᵖ) (x a : R) : Prop where
  rmin : RMin x
  ann : ∀ r : R, x * r = 0 ↔ op r ∈ N
  ax : a * x ≠ 0
  proj : ∀ r : R, ∃ s : R, a * r * x = x * s
  back : ∀ b : R, b * x ≠ 0 → ∃ c : R, a * c * b * x ≠ 0

end ACCPDual

end DartLean
