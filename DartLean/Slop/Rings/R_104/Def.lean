module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.SetTheory.Cardinal.Basic
public import DartLean.Attributes
public import DartLean.Slop.Framework.CountabilityTools
public import Mathlib.RingTheory.Nilpotent.Defs

@[expose] public section

namespace DartLean

/-- DART `RING_000104`, the countable direct product `∏_{i=1}^∞ ℚ[[X, Y]]` of copies of the
two-variable formal power series ring over `ℚ`, with the pointwise (product) ring structure. -/
@[implicit_reducible]
def R_104 := ℕ → MvPowerSeries (Fin 2) ℚ

noncomputable instance : CommRing R_104 := by unfold R_104; infer_instance

instance : Nontrivial R_104 := by unfold R_104; infer_instance

/-- Each factor `ℚ[[X, Y]]` is a domain (`MvPowerSeries.instNoZeroDivisors` over a domain),
so the product is reduced. -/
theorem isReduced_pi_mvPowerSeries : IsReduced (ℕ → MvPowerSeries (Fin 2) ℚ) := inferInstance

instance R_104_isReduced : IsReduced R_104 := isReduced_pi_mvPowerSeries

/-- The characteristic functions of subsets of `ℕ` give an injection `(ℕ → Bool) ↪ R_104`, so
the product is uncountable. -/
theorem R_104_not_countable : ¬ Countable R_104 := by
  intro h
  have : Countable (ℕ → MvPowerSeries (Fin 2) ℚ) := h
  refine not_countable_nat_arrow_bool ?_
  refine Function.Injective.countable
    (f := fun b : ℕ → Bool ↦ (fun n ↦ if b n then 1 else 0 : ℕ → MvPowerSeries (Fin 2) ℚ)) ?_
  intro b c hbc
  funext n
  have hn : (if b n then (1 : MvPowerSeries (Fin 2) ℚ) else 0)
      = (if c n then (1 : MvPowerSeries (Fin 2) ℚ) else 0) := congrFun hbc n
  by_cases hb : b n <;> by_cases hc : c n <;> simp only [hb, hc, reduceIte] at hn ⊢
  · exact absurd hn one_ne_zero
  · exact absurd hn.symm one_ne_zero

/-- The `n`-th coordinate idempotent `Pi.single n 1` of the product. -/
noncomputable def e_104 (n : ℕ) : R_104 := Pi.single n 1

theorem e_104_apply (n m : ℕ) :
    e_104 n m = if m = n then (1 : MvPowerSeries (Fin 2) ℚ) else 0 := by
  simp [e_104, Pi.single_apply, eq_comm]

theorem e_104_ne_zero (n : ℕ) : e_104 n ≠ 0 := by
  intro h
  have h1 : e_104 n n = (0 : R_104) n := congrFun h n
  rw [e_104_apply] at h1
  simp only [reduceIte] at h1
  exact one_ne_zero (h1.trans rfl)

theorem e_104_isIdempotentElem (n : ℕ) : IsIdempotentElem (e_104 n) := by
  funext m
  rw [show ((e_104 n * e_104 n) m) = e_104 n m * e_104 n m from rfl, e_104_apply]
  by_cases h : m = n <;> simp [h]

theorem e_104_orthogonal {i j : ℕ} (h : i ≠ j) : e_104 i * e_104 j = 0 := by
  funext m
  change e_104 i m * e_104 j m = (0 : MvPowerSeries (Fin 2) ℚ)
  rw [e_104_apply, e_104_apply]
  by_cases hi : m = i <;> by_cases hj : m = j <;> simp_all

attribute [dart_ring] R_104

end DartLean
