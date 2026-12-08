module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # A quadratic chart for the relations of a row

The normalized finite-type algebra contains the linear forms encoding the relations of a
row. The chart uses the elementary pair relations of the row in place of exterior powers. -/

namespace DartLean.JapaneseCoherence

open MvPolynomial
open scoped BigOperators

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev K (R : Type u) [CommRing R] := FractionRing R

noncomputable section

private theorem sum_split {A : Type*} [AddCommMonoid A] (p : ι) (f : ι → A) :
    ∑ i, f i = (∑ i : {i // i ≠ p}, f i) + f p := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  exact congrArg (· + f p) (Finset.sum_subtype (p := fun i => i ≠ p)
    (Finset.univ.erase p) (by simp) f)

/-- Coordinates away from a fixed nonzero entry determine a relation over the fraction field. -/
def complete (a : ι → K R) (p : ι) (x : {i // i ≠ p} → K R) (i : ι) : K R :=
  if hi : i = p then -(∑ l : {i // i ≠ p}, a l * x l) / a p else x ⟨i, hi⟩

theorem complete_away (a : ι → K R) {p : ι} (x : {i // i ≠ p} → K R) (i : {i // i ≠ p}) :
    complete a p x i = x i := by
  simp [complete, i.property]

theorem complete_row (a : ι → K R) {p : ι} (hp : a p ≠ 0) (x : {i // i ≠ p} → K R) :
    ∑ i, a i * complete a p x i = 0 := by
  classical
  rw [sum_split p]
  simp only [complete_away]
  simp only [complete, dite_true]
  field_simp
  ring

theorem complete_eq (a : ι → K R) {p : ι} (hp : a p ≠ 0) (x : ι → K R)
    (hx : ∑ i, a i * x i = 0) :
    complete a p (fun i => x i) = x := by
  classical
  funext i
  by_cases hi : i = p
  · subst i
    rw [sum_split p] at hx
    simp only [complete, dite_true]
    apply (div_eq_iff hp).mpr
    linear_combination -hx
  · simp [complete, hi]

/-- The relation supported on the pair of positions `j,i`. -/
def pair (a : ι → K R) (j i : ι) (l : ι) : K R :=
  (if l = i then a j else 0) - (if l = j then a i else 0)

omit [IsDomain R] in
theorem row_pair (a : ι → K R) (j i : ι) : ∑ l, a l * pair a j i l = 0 := by
  classical
  simp [pair, mul_sub, Finset.sum_sub_distrib, mul_comm]

omit [IsDomain R] in
theorem pair_expansion (a x : ι → K R) (hx : ∑ i, a i * x i = 0) (j l : ι) :
    ∑ i, x i * pair a j i l = a j * x l := by
  classical
  simp only [pair, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hl : l = j
  · subst l
    simp only [ite_true]
    simp_rw [mul_comm (x _) (a _)]
    rw [hx, sub_zero, mul_comm]
  · simp [hl, mul_comm]

/-- The index `none` is the quadratic variable, left indices are the retained quadratic
parameters, and right indices are the linear coordinates of a relation. -/
abbrev Vars (p : ι) := Option ({i // i ≠ p} ⊕ {i // i ≠ p})
abbrev Chart (R : Type u) [CommRing R] (p : ι) := MvPolynomial (Vars p) (K R)

variable (a : ι → R) {p : ι}

abbrev h (p : ι) : Chart R p := X none
abbrev y {p : ι} (i : {i // i ≠ p}) : Chart R p := X (some (.inr i))

def parameter (p : ι) (j : ι) : Chart R p :=
  if hj : j = p then
    C ((algebraMap R (K R) (a p)) ^ 2)⁻¹ *
      (h p ^ 2 - ∑ l : {i // i ≠ p},
        C ((algebraMap R (K R) (a l)) ^ 2) * X (some (.inl l)))
  else X (some (.inl ⟨j, hj⟩))

def form (p : ι) (x : ι → K R) : Chart R p :=
  ∑ l : {i // i ≠ p}, C (x l) * y l

theorem parameter_away (l : {i // i ≠ p}) : parameter a p l = X (some (.inl l)) :=
  dite_eq_right l.property

theorem parameter_identity (hp : a p ≠ 0) :
    ∑ j, C ((algebraMap R (K R) (a j)) ^ 2) * parameter a p j = h p ^ 2 := by
  classical
  rw [sum_split p]
  have hp' : algebraMap R (K R) (a p) ^ 2 ≠ 0 :=
    pow_ne_zero _ (fun h => hp ((IsFractionRing.injective R (K R)) (by simpa using h)))
  simp only [parameter_away]
  simp only [parameter, dite_true]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hp', map_one, one_mul, add_sub_cancel]

/-- The generating family of the chart over the original domain. -/
def generator (p : ι) (i : Unit ⊕ ι ⊕ (ι × ι)) : Chart R p :=
  match i with
  | .inl _ => h p
  | .inr (.inl j) => parameter a p j
  | .inr (.inr (j, l)) => form p (pair (algebraMap R (K R) ∘ a) j l)

/-- The finite-type chart as a subalgebra of the polynomial ring over the fraction field. -/
def chartRing (p : ι) : Subalgebra R (Chart R p) :=
  Algebra.adjoin R (Set.range (generator a p))

instance (p : ι) : Algebra.FiniteType R (chartRing a p) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

theorem h_mem (p : ι) : h p ∈ chartRing a p :=
  Algebra.subset_adjoin ⟨.inl (), rfl⟩

theorem parameter_mem (p j : ι) : parameter a p j ∈ chartRing a p :=
  Algebra.subset_adjoin ⟨.inr (.inl j), rfl⟩

theorem pair_mem (p j i : ι) :
    form p (pair (algebraMap R (K R) ∘ a) j i) ∈ chartRing a p :=
  Algebra.subset_adjoin ⟨.inr (.inr (j, i)), rfl⟩

theorem form_pair_pivot (i : {i // i ≠ p}) :
    form p (pair (algebraMap R (K R) ∘ a) p i) = C (algebraMap R (K R) (a p)) * y i := by
  classical
  rw [form, Finset.sum_eq_single i]
  · simp [pair, i.property]
  · intro j _ hj
    have hji : (j : ι) ≠ i := fun h => hj (Subtype.ext h)
    simp [pair, j.property, hji]
  · simp

abbrev ChartField (R : Type u) [CommRing R] (p : ι) := FractionRing (Chart R p)

end
end DartLean.JapaneseCoherence
