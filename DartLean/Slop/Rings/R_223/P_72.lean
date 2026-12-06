module

public import DartLean.Slop.Rings.R_223.Entries
public import DartLean.Slop.RingProperties.P_72.Def
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

/-! # `R_223` is neither left nor right Rickart

Let `A = ∑ₖ Xᵏ E_{2k,2k} ∈ R_223 = R_222⟦X⟧`.  Its left annihilator `l(A)` consists of the
elements whose columns `2k` vanish, its right annihilator `r(A)` of those whose rows `2k` vanish.
Neither is finitely generated (`R_223.P72.not_fg_ker_left`, `R_223.P72.not_fg_ker_right`): the
`(j, j)` entries of an element of `l(A)` or `r(A)` vanish for even `j`, so the scalar part of each
`X`-coefficient is `0`, and the constant coefficient of each of finitely many generators has
vanishing diagonal from some index `n` on.  Since the diagonal of a product of upper triangular
matrices is the product of the diagonals, every combination of the generators has constant
coefficient with zero diagonal beyond `n`, while `E_{2m+1,2m+1} ∈ l(A) ∩ r(A)` for every `m`.

A direct summand of `_R R` is a quotient of `R`, hence finitely generated, so neither `l(A)` nor
`r(A)` is a summand: `R_223` is neither left nor right Rickart.  The non-finite-generation
statements are reused for coherence in `R_223/P_87.lean`. -/

namespace DartLean

open R_222

open PowerSeries

namespace R_223.P72

/-- The witness `A = ∑ₖ Xᵏ E_{2k,2k}`. -/
noncomputable def A : R_223 := PowerSeries.mk fun k => E (2 * k) (2 * k)

theorem ent_A (i j : ℕ) : ent A i j = if i = j ∧ Even i then X ^ (i / 2) else 0 := by
  rw [A, ent_mk]
  ext n
  rw [coeff_mk, e_E le_rfl]
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl⟩ := h1
    rw [coeff_X_pow, ite_eq_left (by omega)]
  · exact absurd ⟨h1.1.trans h1.2.symm, ⟨n, by omega⟩⟩ h2
  · obtain ⟨rfl, k, rfl⟩ := h2
    rw [coeff_X_pow, ite_eq_right (by omega)]
  · rw [map_zero]

theorem ent_sum {ι : Type*} (S : Finset ι) (f : ι → R_223) (i j : ℕ) :
    ent (∑ a ∈ S, f a) i j = ∑ a ∈ S, ent (f a) i j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ent_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ent_add, ih]

/-- The diagonal of a product is the product of the diagonals. -/
theorem ent_mul_diag (t u : R_223) (j : ℕ) : ent (t * u) j j = ent t j j * ent u j j := by
  rw [ent_mul, Finset.sum_eq_single j]
  · intro k hk hkj
    rw [Finset.mem_range] at hk
    rw [ent_eq_zero_of_lt t (show k < j by omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) h

theorem ent_A_even (k : ℕ) : ent A (2 * k) (2 * k) = X ^ k := by
  rw [ent_A, ite_eq_left ⟨rfl, even_two_mul k⟩, Nat.mul_div_cancel_left k two_pos]

theorem diag_zero_of_mul_A {s : R_223} (h : s * A = 0) (k : ℕ) :
    ent s (2 * k) (2 * k) = 0 := by
  have h1 := ent_mul_diag s A (2 * k)
  rw [h, ent_zero, ent_A_even] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right (pow_ne_zero _ X_ne_zero)

theorem diag_zero_of_A_mul {s : R_223} (h : A * s = 0) (k : ℕ) :
    ent s (2 * k) (2 * k) = 0 := by
  have h1 := ent_mul_diag A s (2 * k)
  rw [h, ent_zero, ent_A_even] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ X_ne_zero)

/-- If the even diagonal entries of `s` vanish, then the scalar part of its constant coefficient
is `0`, so that coefficient has vanishing diagonal from some index on. -/
theorem eventually_diag_zero {s : R_223} (h : ∀ k, ent s (2 * k) (2 * k) = 0) :
    ∃ n, ∀ j, n ≤ j → e (coeff (R := R_222) 0 s) j j = 0 := by
  obtain ⟨c, n, hn⟩ := exists_scalar (coeff (R := R_222) 0 s)
  have hc : c = 0 := by
    have h1 := hn (2 * n) (by omega) (2 * n)
    rw [ite_eq_left rfl, ← coeff_ent, h n, map_zero] at h1
    exact h1.symm
  exact ⟨n, fun j hj => by rw [hn j hj j, ite_eq_left rfl, hc]⟩

theorem constantCoeff_ent (t : R_223) (j : ℕ) :
    constantCoeff (ent t j j) = e (coeff (R := R_222) 0 t) j j := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ent]

/-- The key computation: finitely many elements with vanishing even diagonal entries cannot
generate `E_{jj}` (on either side) for a suitable odd `j`. -/
theorem exists_odd_not_combination {ι : Type*} (S : Finset ι) (v : ι → R_223)
    (hS : ∀ a ∈ S, ∀ k, ent (v a) (2 * k) (2 * k) = 0) :
    ∃ j, Odd j ∧ (∀ c : ι → R_223, ∑ a ∈ S, c a * v a ≠ sE j j 1) ∧
      ∀ c : ι → R_223, ∑ a ∈ S, v a * c a ≠ sE j j 1 := by
  choose! N hN using fun a ha => eventually_diag_zero (hS a ha)
  set n := S.sup N
  have hn : ∀ a ∈ S, e (coeff (R := R_222) 0 (v a)) (2 * n + 1) (2 * n + 1) = 0 :=
    fun a ha => hN a ha _ ((Finset.le_sup ha).trans (by omega))
  have hone : constantCoeff (ent (sE (2 * n + 1) (2 * n + 1) 1) (2 * n + 1) (2 * n + 1)) = 1 := by
    rw [ent_sE le_rfl, ite_eq_left ⟨rfl, rfl⟩, map_one]
  refine ⟨2 * n + 1, ⟨n, rfl⟩, fun c hc => ?_, fun c hc => ?_⟩
  · rw [← hc, ent_sum, map_sum, Finset.sum_eq_zero] at hone
    · exact zero_ne_one hone
    · intro a ha
      rw [ent_mul_diag, map_mul, constantCoeff_ent (v a), hn a ha, mul_zero]
  · rw [← hc, ent_sum, map_sum, Finset.sum_eq_zero] at hone
    · exact zero_ne_one hone
    · intro a ha
      rw [ent_mul_diag, map_mul, constantCoeff_ent (v a), hn a ha, zero_mul]

theorem sE_mul_A {j : ℕ} (hj : Odd j) : sE j j 1 * A = 0 := by
  refine ent_ext fun a b => ?_
  rw [ent_zero, ent_mul, Finset.sum_eq_zero]
  intro l _
  rw [ent_sE le_rfl, ent_A]
  split_ifs with h1 h2
  · obtain ⟨-, rfl⟩ := h1
    exact absurd h2.2 (Nat.not_even_iff_odd.mpr hj)
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

theorem A_mul_sE {j : ℕ} (hj : Odd j) : A * sE j j 1 = 0 := by
  refine ent_ext fun a b => ?_
  rw [ent_zero, ent_mul, Finset.sum_eq_zero]
  intro l _
  rw [ent_sE le_rfl, ent_A]
  split_ifs with h1 h2
  · obtain ⟨rfl, ha⟩ := h1
    obtain ⟨rfl, -⟩ := h2
    exact absurd ha (Nat.not_even_iff_odd.mpr hj)
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

/-- The left annihilator `l(A)` is not a finitely generated left ideal. -/
theorem not_fg_ker_left : ¬ (LinearMap.ker (LinearMap.mulRight R_223 A)).FG := by
  rintro ⟨S, hS⟩
  have hmem : ∀ s ∈ S, s * A = 0 := fun s hs => by
    have : s ∈ LinearMap.ker (LinearMap.mulRight R_223 A) := hS ▸ Submodule.subset_span hs
    simpa using this
  obtain ⟨j, hj, hne, -⟩ :=
    exists_odd_not_combination S id fun s hs => diag_zero_of_mul_A (hmem s hs)
  have : sE j j 1 ∈ LinearMap.ker (LinearMap.mulRight R_223 A) := by simpa using sE_mul_A hj
  rw [← hS, Submodule.mem_span_finset] at this
  obtain ⟨c, -, hc⟩ := this
  exact hne c hc

/-- The right annihilator `r(A)` is not a finitely generated right ideal (a left ideal of
`R_223ᵐᵒᵖ`). -/
theorem not_fg_ker_right :
    ¬ (LinearMap.ker (LinearMap.mulRight R_223ᵐᵒᵖ (MulOpposite.op A))).FG := by
  rintro ⟨S, hS⟩
  have hmem : ∀ s ∈ S, A * s.unop = 0 := fun s hs => by
    have : s ∈ LinearMap.ker (LinearMap.mulRight R_223ᵐᵒᵖ (MulOpposite.op A)) :=
      hS ▸ Submodule.subset_span hs
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply] at this
    simpa using congrArg MulOpposite.unop this
  obtain ⟨j, hj, -, hne⟩ :=
    exists_odd_not_combination S MulOpposite.unop fun s hs => diag_zero_of_A_mul (hmem s hs)
  have : MulOpposite.op (sE j j 1) ∈
      LinearMap.ker (LinearMap.mulRight R_223ᵐᵒᵖ (MulOpposite.op A)) := by
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply, ← MulOpposite.op_mul, A_mul_sE hj,
      MulOpposite.op_zero]
  rw [← hS, Submodule.mem_span_finset] at this
  obtain ⟨c, -, hc⟩ := this
  refine hne (fun s => (c s).unop) ?_
  have := congrArg MulOpposite.unop hc
  simpa using this

/-- A direct summand of `_R R` is finitely generated (it is isomorphic to a quotient of `R`). -/
theorem fg_of_isCompl {R : Type*} [Ring R] {K p : Submodule R R} (h : IsCompl K p) : K.FG := by
  rw [← Module.Finite.iff_fg]
  exact Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p K h.symm)

end R_223.P72

open R_223.P72 in
/-- **`RING_000223` is not left Rickart**: the left annihilator of `A = ∑ₖ Xᵏ E_{2k,2k}` is not
finitely generated, so it is not a direct summand. -/
@[dart_ring_property]
theorem not_P_72_left_R_223 : ¬ P_72.left R_223 := fun h => by
  obtain ⟨p, hp⟩ := h A
  exact not_fg_ker_left (fg_of_isCompl hp)

open R_223.P72 in
/-- **`RING_000223` is not right Rickart**: the right annihilator of `A = ∑ₖ Xᵏ E_{2k,2k}` is not
finitely generated, so it is not a direct summand. -/
@[dart_ring_property]
theorem not_P_72_right_R_223 : ¬ P_72.right R_223 := fun h => by
  obtain ⟨p, hp⟩ := h (MulOpposite.op A)
  exact not_fg_ker_right (fg_of_isCompl hp)

end DartLean
