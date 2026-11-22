module

public import DartLean.Slop.Rings.R_70.Order
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace DartLean

/-! # Upper-triangular Toeplitz matrices, and the power-series section of `R_70`

The Toeplitz tail of an element of `R_70` is a formal Laurent series.  Rather than build the
whole Laurent-series quotient, this file constructs only the **upper-triangular** part of the
picture, which is all that the regularity argument needs after normalising the order to `0`:

`toep a` is the matrix with `(i,j)` entry `a_{j-i}` for `i ≤ j` and `0` below the diagonal, for
`a : F⟦X⟧`.  Every column is finite (column `j` lives in rows `0 … j`), the matrix is Toeplitz
from row `0` on, and `toep` is a **ring homomorphism** `F⟦X⟧ →+* R_70` — the product formula is
the honest finite sum `∑_{i ≤ m ≤ j} a_{m-i} b_{j-m}`, which is Cauchy multiplication.

Combined with Mathlib's inversion of a power series with invertible constant term, this produces
genuine *units modulo the finite-rank ideal*, which is what `PROP_000014` needs. -/

open Finsupp

universe u

variable {F : Type u} [Field F]

/-! ### Matrices are determined by their entries -/

theorem E_70.ext_entry {f g : E_70 F} (h : ∀ i j, entry_70 f i j = entry_70 g i j) : f = g :=
  Finsupp.basisSingleOne.ext fun j => Finsupp.ext fun i => h i j

/-! ### The upper-triangular Toeplitz matrix of a power series -/

/-- Column `j` of `toep a`: the vector `(a_j, a_{j-1}, …, a_0, 0, 0, …)`. -/
noncomputable def toepCol (a : PowerSeries F) (j : ℕ) : V_70 F :=
  Finsupp.onFinset (Finset.range (j + 1))
    (fun i => if i ≤ j then PowerSeries.coeff (j - i) a else 0)
    (by
      intro i hi
      rw [Finset.mem_range]
      by_contra hc
      exact hi (ite_eq_right (by omega)))

@[simp] theorem toepCol_apply (a : PowerSeries F) (j i : ℕ) :
    toepCol a j i = if i ≤ j then PowerSeries.coeff (j - i) a else 0 := rfl

/-- The upper-triangular Toeplitz matrix of a power series. -/
noncomputable def toep (a : PowerSeries F) : E_70 F :=
  Finsupp.basisSingleOne.constr F (toepCol a)

theorem entry_toep (a : PowerSeries F) (i j : ℕ) :
    entry_70 (toep a) i j = if i ≤ j then PowerSeries.coeff (j - i) a else 0 := by
  change (toep a) (e_70 j) i = _
  have : (e_70 j : V_70 F) = Finsupp.basisSingleOne j := rfl
  rw [this, toep, Finsupp.basisSingleOne.constr_basis]
  rfl

theorem toeplitz_70_toep (a : PowerSeries F) : Toeplitz_70 (toep a) := by
  refine ⟨0, fun i j _ => ?_⟩
  rw [entry_toep, entry_toep]
  by_cases h : i ≤ j
  · rw [ite_eq_left (by omega), ite_eq_left h, Nat.succ_sub_succ]
  · rw [ite_eq_right (by omega), ite_eq_right h]

@[simp] theorem toep_one : toep (1 : PowerSeries F) = 1 := by
  refine E_70.ext_entry fun i j => ?_
  rw [entry_toep, entry_70_one, PowerSeries.coeff_one]
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
    by_cases h2 : j = i
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem toep_add (a b : PowerSeries F) : toep (a + b) = toep a + toep b := by
  refine E_70.ext_entry fun i j => ?_
  rw [entry_70_add, entry_toep, entry_toep, entry_toep, map_add]
  by_cases h : i ≤ j
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

/-- **Cauchy multiplication is matrix multiplication.** -/
theorem toep_mul (a b : PowerSeries F) : toep (a * b) = toep a * toep b := by
  classical
  refine E_70.ext_entry fun i j => ?_
  rw [entry_70_mul]
  -- extend the sum over the support of column `j` to `Finset.range (j+1)`
  have hsub : (toep b (e_70 j)).support ⊆ Finset.range (j + 1) := by
    intro m hm
    rw [Finset.mem_range]
    by_contra hc
    refine (Finsupp.mem_support_iff.mp hm) ?_
    change entry_70 (toep b) m j = 0
    rw [entry_toep, ite_eq_right (by omega)]
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [show (entry_70 (toep b) m j : F) = 0 from Finsupp.notMem_support_iff.mp hm, zero_mul])]
  -- now cut down to `i ≤ m`
  have hzero : ∀ m ∈ Finset.range (j + 1), m ∉ Finset.Icc i j →
      entry_70 (toep b) m j * entry_70 (toep a) i m = 0 := by
    intro m hm hmn
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hmn
    have him : ¬ (i ≤ m) := by omega
    rw [show entry_70 (toep a) i m = 0 by rw [entry_toep, ite_eq_right him], mul_zero]
  rw [← Finset.sum_subset (s₁ := Finset.Icc i j) (fun m hm => by
      rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega) hzero]
  by_cases hij : i ≤ j
  · -- reindex `m = i + p`
    have hIcc : Finset.Icc i j = (Finset.range (j - i + 1)).image (fun p => i + p) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨m - i, by omega, by omega⟩
      · rintro ⟨p, hp, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (by intro x _ y _ h; exact Nat.add_left_cancel h)]
    rw [entry_toep, ite_eq_left hij, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    rw [entry_toep, entry_toep, ite_eq_left (by omega), ite_eq_left (by omega),
      show j - (i + p) = j - i - p by omega, show i + p - i = p by omega, mul_comm]
  · rw [entry_toep, ite_eq_right hij,
      show Finset.Icc i j = (∅ : Finset ℕ) from Finset.Icc_eq_empty (by omega)]
    simp

/-- `toep` as a ring homomorphism into Bergman's ring over `F`. -/
noncomputable def toepR (F : Type u) [Field F] : PowerSeries F →+* ↥(R_70sub F) where
  toFun a := ⟨toep a, toeplitz_70_toep a⟩
  map_one' := Subtype.ext toep_one
  map_mul' a b := Subtype.ext (toep_mul a b)
  map_zero' := Subtype.ext (by
    refine E_70.ext_entry fun i j => ?_
    rw [entry_toep]
    change (if i ≤ j then PowerSeries.coeff (j - i) (0 : PowerSeries F) else 0) = (0 : E_70 F) (e_70 j) i
    simp)
  map_add' a b := Subtype.ext (toep_add a b)

end DartLean
