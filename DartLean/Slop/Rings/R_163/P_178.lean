module

public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.Slop.Rings.R_163.P_27

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000163` is not subdirectly irreducible (`PROP_000178`)

The degree filtration `J n = {f | dg i f = 0 for all i < n}` consists of two-sided ideals
(`dg_mul`), each containing `a₀ⁿ ≠ 0`, and a nonzero `f` has a nonzero component `dg d f`, so
`f ∉ J (d+1)`.  Hence there is no monolith. -/

/-- The two-sided ideal of elements with vanishing components in degrees `< n`. -/
noncomputable def degIdeal163 (n : ℕ) : TwoSidedIdeal R_163 := TwoSidedIdeal.mk'
  {g | ∀ i < n, dg i g = 0} (fun i _ => by simp)
  (fun hx hy i hi => by simp [dg_add, hx i hi, hy i hi])
  (fun {x} hx i hi => by
    have : dg i (-x) = -dg i x := by simp [dg]
    simp [this, hx i hi])
  (fun {x y} hy i hi => by
    rw [dg_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hy p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero])
  (fun {x y} hx i hi => by
    rw [dg_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hx p.1 (by have := Finset.mem_antidiagonal.mp hp; omega), zero_mul])

lemma mem_degIdeal163 {n : ℕ} {g : R_163} : g ∈ degIdeal163 n ↔ ∀ i < n, dg i g = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

lemma a0_pow_mem_degIdeal163 (n : ℕ) : v163 (va 0) ^ n ∈ degIdeal163 n := by
  rw [mem_degIdeal163]
  intro i hi
  have h : psi163 (v163 (va 0) ^ n) = Polynomial.monomial n (v163 (va 0) ^ n) := by
    rw [map_pow, psi163_v163, Polynomial.monomial_pow, one_mul]
  rw [dg, h, Polynomial.coeff_monomial]
  simp [Nat.ne_of_gt hi]

lemma a0_pow_ne_zero163 (n : ℕ) : v163 (va 0) ^ n ≠ 0 := by
  intro h
  have := congrArg toPoly163 h
  rw [map_pow, toPoly163_a0, map_zero] at this
  exact (Polynomial.monic_X_pow n).ne_zero this

@[dart_ring_property]
theorem not_P_178_R_163 : ¬ P_178 R_163 := by
  refine SubdirectlyIrreducibleChain.not_P_178 degIdeal163 (fun n h0 => ?_) (fun f hf => ?_)
  · have hmem := a0_pow_mem_degIdeal163 n
    rw [h0, TwoSidedIdeal.mem_bot] at hmem
    exact a0_pow_ne_zero163 n hmem
  · obtain ⟨d, hd⟩ := exists_dg_ne_zero hf
    exact ⟨d + 1, fun h => hd (mem_degIdeal163.mp h d d.lt_succ_self)⟩

end DartLean
