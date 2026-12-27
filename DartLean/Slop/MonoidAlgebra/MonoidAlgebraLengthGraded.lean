module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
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

/-! # Monoid algebras graded by a length function

Let `A` be a monoid carrying a *length* `ℓ : A → ℕ` which is additive (`ℓ (a*b) = ℓ a + ℓ b`) and
detects the identity (`ℓ a = 0 → a = 1`), and suppose `A` has Mathlib's `UniqueProds`.  Then for
a coefficient ring `R` without zero divisors:

* `MonoidAlgebraLength.eq_single_one_of_isUnit` — **every unit of `R[A]` is a scalar**, i.e. of
  the form `single 1 c`.  The top-length support elements of `u` and of its inverse multiply to
  a support element of `1`, which is `1`, so the top length on both sides is `0`.
* `MonoidAlgebraLength.jacobson_eq_bot` — hence **`R[A]` is semiprimitive** (DART's
  `PROP_000006`) when `R` is a division ring: a nonzero `f` in the radical would be a nonzero
  scalar, and `1 + (-c⁻¹)·f = 0` is not a unit.

This is the non-ordered counterpart of `DartLean.OrderedGroupAlgebra.jacobson_eq_bot`, which
needs `A` to be a linearly ordered abelian *group*.  Here `A` is merely a monoid with a length —
the situation for a monoid presented by length-preserving relations, such as Malcev's monoid
`M_59` (DART's `RING_000059`).

`AddMonoidAlgebra.supDegree_mul` does not apply to a multiplicative grading monoid. -/

namespace MonoidAlgebraLength

open Finsupp

variable {R A : Type*} [Semiring R] [Monoid A]

/-- A nonzero element of a `MonoidAlgebra` has nonempty support. -/
theorem support_nonempty {f : MonoidAlgebra R A} (hf : f ≠ 0) : f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  simpa using hf

theorem coeff_one_of_ne {x : A} (hx : x ≠ 1) : (1 : MonoidAlgebra R A).coeff x = 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne hx

variable (ℓ : A → ℕ)

theorem length_one (hmul : ∀ a b : A, ℓ (a * b) = ℓ a + ℓ b) : ℓ 1 = 0 := by
  have h := hmul 1 1
  rw [mul_one] at h
  omega

/-- **Unique products at the top of the length filtration.**  Among two nonempty finite sets one
can always choose a uniquely represented product whose two factors have *maximal* length. -/
theorem exists_uniqueMul_top [UniqueProds A] (hmul : ∀ a b : A, ℓ (a * b) = ℓ a + ℓ b)
    {S T : Finset A} (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ T, UniqueMul S T a b ∧ (∀ c ∈ S, ℓ c ≤ ℓ a) ∧ (∀ d ∈ T, ℓ d ≤ ℓ b) := by
  classical
  set n := (S.image ℓ).max' (hS.image ℓ) with hn
  set m := (T.image ℓ).max' (hT.image ℓ) with hm
  have hlen_le_S : ∀ c ∈ S, ℓ c ≤ n := fun c hc =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem ℓ hc)
  have hlen_le_T : ∀ d ∈ T, ℓ d ≤ m := fun d hd =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem ℓ hd)
  have hSn : {c ∈ S | ℓ c = n}.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image ℓ) (hS.image ℓ))
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  have hTm : {d ∈ T | ℓ d = m}.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (Finset.max'_mem (T.image ℓ) (hT.image ℓ))
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨a, ha, b, hb, hu⟩ := UniqueProds.uniqueMul_of_nonempty hSn hTm
  obtain ⟨haS, han⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, hbm⟩ := Finset.mem_filter.mp hb
  refine ⟨a, haS, b, hbT, fun c d hc hd hcd => ?_, fun c hc => han ▸ hlen_le_S c hc,
    fun d hd => hbm ▸ hlen_le_T d hd⟩
  have hsum : ℓ c + ℓ d = n + m := by
    rw [← hmul, hcd, hmul, han, hbm]
  exact hu (Finset.mem_filter.mpr ⟨hc, by have := hlen_le_S c hc; have := hlen_le_T d hd; omega⟩)
    (Finset.mem_filter.mpr ⟨hd, by have := hlen_le_S c hc; have := hlen_le_T d hd; omega⟩) hcd

variable [NoZeroDivisors R] [Nontrivial R]

/-- **Units of a length-graded monoid algebra are scalars.** -/
theorem eq_single_one_of_isUnit [UniqueProds A] (hmul : ∀ a b : A, ℓ (a * b) = ℓ a + ℓ b)
    (hone : ∀ a : A, ℓ a = 0 → a = 1) {u : MonoidAlgebra R A} (hu : IsUnit u) :
    u = MonoidAlgebra.single 1 (u.coeff 1) := by
  classical
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hw
    exact zero_ne_one hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact zero_ne_one hw
  obtain ⟨a, ha, b, hb, huniq, hamax, -⟩ :=
    exists_uniqueMul_top ℓ hmul (support_nonempty hu0) (support_nonempty hw0)
  have hcoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
  rw [hw] at hcoeff
  have hne : (1 : MonoidAlgebra R A).coeff (a * b) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  have hab : a * b = 1 := by
    by_contra hc
    exact hne (coeff_one_of_ne hc)
  have hla : ℓ a = 0 := by
    have := hmul a b
    rw [hab, length_one ℓ hmul] at this
    omega
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : (1 : A) = x
  · simp [← hx]
  · have : u.coeff x = 0 := by
      by_contra hxu
      exact hx (hone x (by
        have := hamax x (Finsupp.mem_support_iff.mpr hxu)
        omega)).symm
    have hx' : x ≠ (1 : A) := Ne.symm hx
    simp [this, hx']

/-- **A length-graded monoid algebra over a division ring is semiprimitive.** -/
theorem jacobson_eq_bot {R A : Type*} [DivisionRing R] [Monoid A] [UniqueProds A] (ℓ : A → ℕ)
    (hmul : ∀ a b : A, ℓ (a * b) = ℓ a + ℓ b) (hone : ∀ a : A, ℓ a = 0 → a = 1) :
    Ring.jacobson (MonoidAlgebra R A) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  -- `1 + f` is a unit, hence a scalar, hence so is `f`
  have hunit : IsUnit (1 + (1 : MonoidAlgebra R A) * f) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf _
  rw [one_mul] at hunit
  obtain ⟨d, hd⟩ : ∃ d : R, (1 : MonoidAlgebra R A) + f = MonoidAlgebra.single 1 d :=
    ⟨_, eq_single_one_of_isUnit ℓ hmul hone hunit⟩
  have hfs : f = MonoidAlgebra.single 1 (d - 1) := by
    rw [MonoidAlgebra.single_sub, ← MonoidAlgebra.one_def, ← hd]
    abel
  set c : R := d - 1 with hc
  have hcne : c ≠ 0 := by
    rintro hc0
    rw [hc0, MonoidAlgebra.single_eq_zero.mpr rfl] at hfs
    exact hf0 hfs
  -- then `1 + (-c⁻¹) • f = 0`, which is not a unit
  have hz : (1 : MonoidAlgebra R A) + MonoidAlgebra.single 1 (-c⁻¹) * f = 0 := by
    rw [hfs, MonoidAlgebra.single_mul_single, one_mul, neg_mul, inv_mul_cancel₀ hcne,
      MonoidAlgebra.one_def, ← MonoidAlgebra.single_add]
    simp
  have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf (MonoidAlgebra.single 1 (-c⁻¹))
  rw [hz] at this
  exact not_isUnit_zero this

end MonoidAlgebraLength

end DartLean
