module

public import DartLean.Slop.MonoidAlgebra.MonoidAlgebraExtremeSupport
public import Mathlib.RingTheory.Jacobson.Radical

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

/-! # `J(R[A]) = 0` for a domain `R` and a linearly ordered abelian group `A`

If `R` is a (possibly noncommutative) domain and `A` is a nontrivial linearly ordered abelian
group, then the group algebra `R[A]` is **semiprimitive** (`PROP_000006`).  This is the
elementary special case of Amitsur's theorem, and it covers DART's `RING_000117 = ℚ[ℚ]`.

The argument is the classical extreme-support ("trivial units") one, built on
`DartLean.AddMonoidAlgebraSupport`:

* `min'_eq_max'_of_isUnit` — **units are monomials.**  If `u·w = 1` then the extreme-coefficient
  formula `coeff_mul_max'`/`coeff_mul_min'` gives `max u + max w = 0 = min u + min w`, and
  `min ≤ max` on both factors forces `min u = max u` (and `min w = max w`);
  `exists_single_of_isUnit` packages this as `u = single g c` with `c ≠ 0`.
* `jacobson_eq_bot` — if `0 ≠ f ∈ J(R[A])`, pick any `c > 0` and set `g = c − min (supp f)`.
  Then `u = 1 + x^g·f` has `u_0 = 1` (because `supp (x^g f) = g + supp f` sits strictly above `0`)
  and `u_{g + max supp f} = f_{max supp f} ≠ 0` with `g + max supp f ≥ c > 0`.  So `u` has at
  least two support exponents, contradicting that it is a unit. -/

namespace OrderedGroupAlgebra

open Finsupp AddMonoidAlgebraSupport

variable {R A : Type*} [Ring R] [AddCommGroup A]

theorem coeff_one_of_ne {x : A} (hx : x ≠ 0) : (1 : AddMonoidAlgebra R A).coeff x = 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne hx

variable [NoZeroDivisors R] [LinearOrder A] [IsOrderedCancelAddMonoid A]

/-- If a product `u * w` is `1`, the two maximal support exponents sum to `0`. -/
theorem max'_add_max'_eq_zero {u w : AddMonoidAlgebra R A} (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : u * w = 1) :
    u.coeff.support.max' (support_nonempty hu) + w.coeff.support.max' (support_nonempty hw)
      = 0 := by
  by_contra hne
  have hM := coeff_mul_max' hu hw
  rw [huw, coeff_one_of_ne hne] at hM
  exact mul_ne_zero (coeff_max'_ne_zero hu) (coeff_max'_ne_zero hw) hM.symm

/-- If a product `u * w` is `1`, the two minimal support exponents sum to `0`. -/
theorem min'_add_min'_eq_zero {u w : AddMonoidAlgebra R A} (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : u * w = 1) :
    u.coeff.support.min' (support_nonempty hu) + w.coeff.support.min' (support_nonempty hw)
      = 0 := by
  by_contra hne
  have hM := coeff_mul_min' hu hw
  rw [huw, coeff_one_of_ne hne] at hM
  exact mul_ne_zero (coeff_min'_ne_zero hu) (coeff_min'_ne_zero hw) hM.symm

variable [Nontrivial R]

/-- **Units of `R[A]` are monomials**, in the weak form that says the support of a unit has a
single element: its least and greatest exponents agree. -/
theorem min'_eq_max'_of_isUnit {u : AddMonoidAlgebra R A} (hu : IsUnit u) (hu0 : u ≠ 0) :
    u.coeff.support.min' (support_nonempty hu0)
      = u.coeff.support.max' (support_nonempty hu0) := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact one_ne_zero hw.symm
  refine le_antisymm (Finset.min'_le_max' _ _) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := max'_add_max'_eq_zero hu0 hw0 hw
  have h2 := min'_add_min'_eq_zero hu0 hw0 hw
  have hstep :
      u.coeff.support.min' (support_nonempty hu0) + w.coeff.support.min' (support_nonempty hw0)
        < u.coeff.support.max' (support_nonempty hu0)
          + w.coeff.support.max' (support_nonempty hw0) :=
    add_lt_add_of_lt_of_le hlt (Finset.min'_le_max' _ _)
  rw [h1, h2] at hstep
  exact lt_irrefl _ hstep

/-- The full "trivial units" statement: a unit of `R[A]` is `single g c` for some `c ≠ 0`. -/
theorem exists_single_of_isUnit {u : AddMonoidAlgebra R A} (hu : IsUnit u) :
    ∃ (g : A) (c : R), c ≠ 0 ∧ u = AddMonoidAlgebra.single g c := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero hu
  have hmm := min'_eq_max'_of_isUnit hu hu0
  set g := u.coeff.support.min' (support_nonempty hu0) with hg
  refine ⟨g, u.coeff g, coeff_min'_ne_zero hu0, ?_⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : g = x
  · simp [hx]
  · have hzero : u.coeff x = 0 := by
      by_contra hne
      have hmem : x ∈ u.coeff.support := Finsupp.mem_support_iff.mpr hne
      exact hx (le_antisymm (Finset.min'_le _ _ hmem) (hmm ▸ Finset.le_max' _ _ hmem))
    have hx' : x ≠ g := Ne.symm hx
    simp [hzero, hx']

variable (R A) in
/-- **`R[A]` is semiprimitive** for `R` a domain and `A` a nontrivial linearly ordered abelian
group. -/
theorem jacobson_eq_bot [Nontrivial A] : Ring.jacobson (AddMonoidAlgebra R A) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  obtain ⟨c, hc⟩ : ∃ c : A, 0 < c := by
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    rcases hx.lt_or_gt with h | h
    · exact ⟨-x, by simpa using h⟩
    · exact ⟨x, h⟩
  set a := f.coeff.support.min' (support_nonempty hf0) with ha
  set b := f.coeff.support.max' (support_nonempty hf0) with hb
  have hab : a ≤ b := Finset.min'_le_max' _ _
  set g : A := c - a with hgdef
  set u : AddMonoidAlgebra R A := 1 + AddMonoidAlgebra.single g 1 * f with hudef
  have hu : IsUnit u := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf _
  -- the coefficients of `x^g · f`
  have hyf : ∀ h : A, (AddMonoidAlgebra.single g (1 : R) * f).coeff h = f.coeff (-g + h) := by
    intro h
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  -- `u` has constant coefficient `1`
  have hu0coeff : u.coeff 0 = 1 := by
    have hnot : f.coeff (-g) = 0 := by
      refine Finsupp.notMem_support_iff.mp fun hmem => ?_
      have hle : a ≤ -g := Finset.min'_le _ _ hmem
      rw [hgdef, neg_sub] at hle
      -- `hle : a ≤ a - c`
      exact absurd (le_sub_iff_add_le.mp hle) (not_le.mpr (lt_add_of_pos_right a hc))
    rw [hudef]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, hyf, add_zero, hnot,
      AddMonoidAlgebra.coeff_one_zero]
  -- the exponent `g + b` is positive and carries a nonzero coefficient of `u`
  have hgb_pos : 0 < g + b := by
    have h : a + (c - a) ≤ b + (c - a) := by gcongr
    have e1 : a + (c - a) = c := by abel
    have e2 : b + (c - a) = g + b := by rw [hgdef]; abel
    rw [e1, e2] at h
    exact lt_of_lt_of_le hc h
  have hugb : u.coeff (g + b) = f.coeff b := by
    rw [hudef]
    simp only [AddMonoidAlgebra.coeff_add, add_apply, hyf,
      coeff_one_of_ne (ne_of_gt hgb_pos), zero_add]
    congr 1
    abel
  have hune : u ≠ 0 := by
    intro h
    rw [h] at hu0coeff
    simp at hu0coeff
  have hmem0 : (0 : A) ∈ u.coeff.support :=
    Finsupp.mem_support_iff.mpr (by rw [hu0coeff]; exact one_ne_zero)
  have hmemgb : g + b ∈ u.coeff.support :=
    Finsupp.mem_support_iff.mpr (by rw [hugb]; exact coeff_max'_ne_zero hf0)
  have hmin : u.coeff.support.min' (support_nonempty hune) ≤ 0 := Finset.min'_le _ _ hmem0
  have hmax : g + b ≤ u.coeff.support.max' (support_nonempty hune) := Finset.le_max' _ _ hmemgb
  have hmm := min'_eq_max'_of_isUnit hu hune
  exact absurd (lt_of_lt_of_le hgb_pos (hmax.trans (hmm ▸ hmin))) (lt_irrefl 0)

end OrderedGroupAlgebra

end DartLean
