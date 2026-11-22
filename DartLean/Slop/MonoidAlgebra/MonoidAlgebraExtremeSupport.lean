module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Monoid.Defs

@[expose] public section

namespace DartLean

/-! # Extreme support elements of a product in an `AddMonoidAlgebra`

For a grading monoid `A` that is **linearly ordered** and a coefficient semiring `R` with
`NoZeroDivisors`, the largest (resp. smallest) element of the support of a product `f * g` is
the sum of the largest (resp. smallest) elements of the supports of `f` and `g`:

  `max' (supp (f*g)) = max' (supp f) + max' (supp g)`,
  `min' (supp (f*g)) = min' (supp f) + min' (supp g)`.

This is the "leading/trailing term of a product" statement for group and monoid algebras.

Mathlib's `AddMonoidAlgebra.supDegree_mul` (`Mathlib/Algebra/MonoidAlgebra/Degree.lean`) does
**not** cover this case: `supDegree` needs `[SemilatticeSup B] [OrderBot B]` on the target, so for
a grading monoid with no bottom element (`ℚ`, `ℤ`, any group) the only available target is
`WithBot A`, which fails the `[AddLeftStrictMono B] [AddRightStrictMono B]` hypotheses of that
section because `⊥ + x = ⊥`.  Working directly with `Finset.max'`/`Finset.min'` on the support —
a nonempty `Finset A` — avoids the typeclass obstruction entirely.

Everything rests on `AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd`
(`Mathlib/Algebra/MonoidAlgebra/NoZeroDivisors.lean`) together with `uniqueAdd_max'`/
`uniqueAdd_min'`: in a linear order the pair of extreme support elements is the only pair
summing to the extreme value.

As a byproduct `mul_ne_zero_of_linearOrder` reproves `NoZeroDivisors` in this setting without
going through `UniqueSums`. -/

namespace AddMonoidAlgebraSupport

open Finsupp

variable {R A : Type*} [Semiring R] [AddCommMonoid A]

/-- A nonzero element of an `AddMonoidAlgebra` has nonempty support. -/
theorem support_nonempty {f : AddMonoidAlgebra R A} (hf : f ≠ 0) :
    f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  simpa using hf

variable [LinearOrder A]

theorem coeff_max'_ne_zero {f : AddMonoidAlgebra R A} (hf : f ≠ 0) :
    f.coeff (f.coeff.support.max' (support_nonempty hf)) ≠ 0 :=
  Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)

theorem coeff_min'_ne_zero {f : AddMonoidAlgebra R A} (hf : f ≠ 0) :
    f.coeff (f.coeff.support.min' (support_nonempty hf)) ≠ 0 :=
  Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)

variable [IsOrderedCancelAddMonoid A]

/-- In a linearly ordered additive monoid the pair of *maximal* elements of two nonempty finsets
is the only pair of elements summing to the sum of the maxima. -/
theorem uniqueAdd_max' {s t : Finset A} (hs : s.Nonempty) (ht : t.Nonempty) :
    UniqueAdd s t (s.max' hs) (t.max' ht) := by
  intro a b ha hb hab
  have h1 : a ≤ s.max' hs := Finset.le_max' _ _ ha
  have h2 : b ≤ t.max' ht := Finset.le_max' _ _ hb
  constructor
  · by_contra hne
    exact absurd hab (ne_of_lt (add_lt_add_of_lt_of_le (lt_of_le_of_ne h1 hne) h2))
  · by_contra hne
    exact absurd hab (ne_of_lt (add_lt_add_of_le_of_lt h1 (lt_of_le_of_ne h2 hne)))

/-- The `min'` mirror of `uniqueAdd_max'`. -/
theorem uniqueAdd_min' {s t : Finset A} (hs : s.Nonempty) (ht : t.Nonempty) :
    UniqueAdd s t (s.min' hs) (t.min' ht) := by
  intro a b ha hb hab
  have h1 : s.min' hs ≤ a := Finset.min'_le _ _ ha
  have h2 : t.min' ht ≤ b := Finset.min'_le _ _ hb
  constructor
  · by_contra hne
    exact absurd hab.symm
      (ne_of_lt (add_lt_add_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm hne)) h2))
  · by_contra hne
    exact absurd hab.symm
      (ne_of_lt (add_lt_add_of_le_of_lt h1 (lt_of_le_of_ne h2 (Ne.symm hne))))

/-- The coefficient of `f * g` at the sum of the two maximal support elements is the product of
the two leading coefficients — in particular it is nonzero. -/
theorem coeff_mul_max' {f g : AddMonoidAlgebra R A} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coeff (f.coeff.support.max' (support_nonempty hf)
        + g.coeff.support.max' (support_nonempty hg))
      = f.coeff (f.coeff.support.max' (support_nonempty hf))
        * g.coeff (g.coeff.support.max' (support_nonempty hg)) :=
  AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd (uniqueAdd_max' _ _)

/-- The `min'` mirror of `coeff_mul_max'`. -/
theorem coeff_mul_min' {f g : AddMonoidAlgebra R A} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coeff (f.coeff.support.min' (support_nonempty hf)
        + g.coeff.support.min' (support_nonempty hg))
      = f.coeff (f.coeff.support.min' (support_nonempty hf))
        * g.coeff (g.coeff.support.min' (support_nonempty hg)) :=
  AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd (uniqueAdd_min' _ _)

/-- Every element of the support of a product is at most the sum of the two maxima. -/
theorem le_max'_add_max' {f g : AddMonoidAlgebra R A} (hf : f ≠ 0) (hg : g ≠ 0)
    {x : A} (hx : x ∈ (f * g).coeff.support) :
    x ≤ f.coeff.support.max' (support_nonempty hf)
      + g.coeff.support.max' (support_nonempty hg) := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset f g hx)
  exact add_le_add (Finset.le_max' _ _ ha) (Finset.le_max' _ _ hb)

/-- Every element of the support of a product is at least the sum of the two minima. -/
theorem min'_add_min'_le {f g : AddMonoidAlgebra R A} (hf : f ≠ 0) (hg : g ≠ 0)
    {x : A} (hx : x ∈ (f * g).coeff.support) :
    f.coeff.support.min' (support_nonempty hf)
      + g.coeff.support.min' (support_nonempty hg) ≤ x := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset f g hx)
  exact add_le_add (Finset.min'_le _ _ ha) (Finset.min'_le _ _ hb)

variable [NoZeroDivisors R]

/-- `AddMonoidAlgebra R A` has no zero divisors when `A` is linearly ordered and `R` has none:
the leading coefficients multiply. -/
theorem mul_ne_zero_of_linearOrder {f g : AddMonoidAlgebra R A} (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 := by
  intro h
  have hc := coeff_mul_max' hf hg
  rw [h] at hc
  exact mul_ne_zero (coeff_max'_ne_zero hf) (coeff_max'_ne_zero hg) (by simpa using hc.symm)

/-- **The leading exponent of a product is the sum of the leading exponents.** -/
theorem max'_support_mul {f g : AddMonoidAlgebra R A} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coeff.support.max' (support_nonempty (mul_ne_zero_of_linearOrder hf hg))
      = f.coeff.support.max' (support_nonempty hf)
        + g.coeff.support.max' (support_nonempty hg) := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx => le_max'_add_max' hf hg hx)
    (Finset.le_max' _ _ ?_)
  rw [Finsupp.mem_support_iff, coeff_mul_max' hf hg]
  exact mul_ne_zero (coeff_max'_ne_zero hf) (coeff_max'_ne_zero hg)

/-- **The trailing exponent of a product is the sum of the trailing exponents.** -/
theorem min'_support_mul {f g : AddMonoidAlgebra R A} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coeff.support.min' (support_nonempty (mul_ne_zero_of_linearOrder hf hg))
      = f.coeff.support.min' (support_nonempty hf)
        + g.coeff.support.min' (support_nonempty hg) := by
  refine le_antisymm (Finset.min'_le _ _ ?_)
    (Finset.le_min' _ _ _ fun x hx => min'_add_min'_le hf hg hx)
  rw [Finsupp.mem_support_iff, coeff_mul_min' hf hg]
  exact mul_ne_zero (coeff_min'_ne_zero hf) (coeff_min'_ne_zero hg)

end AddMonoidAlgebraSupport

end DartLean
