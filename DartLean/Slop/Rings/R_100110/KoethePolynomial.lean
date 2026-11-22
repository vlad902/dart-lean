module

public import DartLean.Slop.RingProperties.P_33.Def

import TauCeti.RingTheory.Jacobson.Basic
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Rings.R_100110.KoetheLocal

@[expose] public section

/-!
# The Köthe counterexample kills `MP_12` for NI rings (`P_33`)

Krempa's argument (J. Krempa, *Logical connections between some open problems concerning nil
rings*, Fund. Math. **76** (1972) 121–130, Thm. 1 and the proof of Thm. 2) that
"`N[x]` nil ⟹ `M₂(N)` nil", run in the contrapositive on the vendored Köthe counterexample
(`DartLean/Slop/Rings/R_100110/KoetheLocal.lean`).  This replaces Smoktunowicz's nil algebra with non-nil
polynomial ring (A. Smoktunowicz, *Polynomial rings over nil rings need not be nil*, J. Algebra
**233** (2000) 427–436).

Let `R` be a ring, `I` a nil two-sided ideal and `W ∈ M₂(I)` not nilpotent.

* If `R[X]` were NI, every polynomial with coefficients in `I` would be nilpotent (a sum of
  nilpotent monomials `C a * X^k`), so `I[X]` would be a nil ideal of `R[X]`, hence inside
  `J(R[X])`.
* Then `W' := (C (W i j) * X)ᵢⱼ ∈ M₂(J(R[X])) = J(M₂(R[X]))`, so `1 - W'` is a unit.
* Reading off coefficients of `U * (1 - W') = 1` gives `Uₖ = Wᵏ` for the coefficient matrices
  `Uₖ` of `U`; these vanish for large `k`, so `W` is nilpotent — contradiction.

The counterexample ring is local with maximal ideal `I` nil, so it is NI (`Nil(R) = I`), and
`R[X]` is not: `¬ MP_12 P_33`.
-/

namespace DartLean

namespace R_100110

open Polynomial

universe u

variable {R : Type u} [Ring R]

/-- The matrix `(C (W i j) * X)ᵢⱼ` of polynomials, i.e. `W X`. -/
noncomputable def linX {n : Type*} (W : Matrix n n R) : Matrix n n R[X] := W.map (fun a => C a * X)

theorem linX_apply {n : Type*} (W : Matrix n n R) (i j : n) : linX W i j = C (W i j) * X := rfl

/-- Coefficients of a matrix of polynomials times `(C (W l j) * X)ₗⱼ`, in degree `k + 1`. -/
theorem coeff_mul_map_succ {n : Type*} [Fintype n] (U : Matrix n n R[X]) (W : Matrix n n R)
    (i j : n) (k : ℕ) :
    ((U * linX W : Matrix n n R[X]) i j).coeff (k + 1) =
      (U.map (fun p => p.coeff k) * W) i j := by
  simp only [linX_apply, Matrix.mul_apply, finsetSum_coeff, ← mul_assoc, coeff_mul_X,
    coeff_mul_C, Matrix.map_apply]

/-- Coefficients of a matrix of polynomials times `(C (W l j) * X)ₗⱼ`, in degree `0`. -/
theorem coeff_mul_map_zero {n : Type*} [Fintype n] (U : Matrix n n R[X]) (W : Matrix n n R)
    (i j : n) : ((U * linX W : Matrix n n R[X]) i j).coeff 0 = 0 := by
  simp only [linX_apply, Matrix.mul_apply, finsetSum_coeff, ← mul_assoc,
    coeff_mul_X_zero, Finset.sum_const_zero]

/-- **`1 - W X` invertible in `Mₙ(R[X])` forces `W` nilpotent**: the left inverse has
coefficient matrices `Wᵏ`, which vanish past its degree. -/
theorem isNilpotent_of_isUnit_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n R) (h : IsUnit (1 - linX W : Matrix n n R[X])) :
    IsNilpotent W := by
  obtain ⟨U, hU⟩ := h.exists_left_inv
  have hU' : U = 1 + U * linX W := by
    rw [← hU, mul_sub, mul_one]; abel
  have hone : (1 : Matrix n n R[X]) = (1 : Matrix n n R).map C := (Matrix.map_one _ C_0 C_1).symm
  have key : ∀ k, U.map (fun p => p.coeff k) = W ^ k := by
    intro k
    induction k with
    | zero =>
      ext i j
      have := congrArg (fun M : Matrix n n R[X] => (M i j).coeff 0) hU'
      simp only [Matrix.add_apply, coeff_add, coeff_mul_map_zero, add_zero, hone,
        Matrix.map_apply, coeff_C_zero] at this
      simpa [pow_zero] using this
    | succ k ih =>
      ext i j
      have := congrArg (fun M : Matrix n n R[X] => (M i j).coeff (k + 1)) hU'
      simp only [Matrix.add_apply, coeff_add, coeff_mul_map_succ, hone, Matrix.map_apply,
        coeff_C_succ, zero_add, ih] at this
      simpa [pow_succ] using this
  classical
  let N : ℕ := Finset.univ.sup fun ij : n × n => (U ij.1 ij.2).natDegree
  refine ⟨N + 1, ?_⟩
  rw [← key]
  ext i j
  simp only [Matrix.map_apply, Matrix.zero_apply]
  apply coeff_eq_zero_of_natDegree_lt
  have : (U i j).natDegree ≤ N :=
    Finset.le_sup (f := fun ij : n × n => (U ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  omega

/-- If `R[X]` is NI, every polynomial with coefficients in a nil two-sided ideal is nilpotent. -/
theorem isNilpotent_of_coeff_mem (hP : P_33 R[X]) (I : TwoSidedIdeal R)
    (hI : ∀ x ∈ I, IsNilpotent x) (f : R[X]) (hf : ∀ k, f.coeff k ∈ I) : IsNilpotent f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ IsNilpotent (fun a b ha hb => hP.1 a b ha hb) IsNilpotent.zero ?_
  intro k _
  obtain ⟨m, hm⟩ := hI _ (hf k)
  refine ⟨m, ?_⟩
  rw [(commute_X_pow (C (f.coeff k)) k).symm.mul_pow, ← C_pow, hm, C_0, zero_mul]

/-- A polynomial whose coefficients lie in a two-sided ideal `I` keeps that property after left
multiplication. -/
theorem coeff_mul_mem_left (I : TwoSidedIdeal R) (y f : R[X]) (hf : ∀ k, f.coeff k ∈ I)
    (k : ℕ) : (y * f).coeff k ∈ I := by
  rw [coeff_mul]
  exact Finset.sum_induction _ (· ∈ I) (fun _ _ => I.add_mem) I.zero_mem
    fun p _ => I.mul_mem_left _ _ (hf p.2)

/-- **`R[X]` NI and `I` nil ⟹ `I[X] ⊆ J(R[X])`.** -/
theorem mem_jacobson_of_coeff_mem (hP : P_33 R[X]) (I : TwoSidedIdeal R)
    (hI : ∀ x ∈ I, IsNilpotent x) (f : R[X]) (hf : ∀ k, f.coeff k ∈ I) :
    f ∈ Ring.jacobson R[X] := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  exact (isNilpotent_of_coeff_mem hP I hI _ (coeff_mul_mem_left I y f hf)).isUnit_one_add

/-- **Krempa's implication, contrapositive**: a nil ideal `I` with a non-nilpotent matrix in
`M₂(I)` makes `R[X]` not NI. -/
theorem not_P_33_polynomial (I : TwoSidedIdeal R) (hI : ∀ x ∈ I, IsNilpotent x)
    (W : Matrix (Fin 2) (Fin 2) R) (hW : W ∈ TwoSidedIdeal.matrix (Fin 2) I)
    (hWn : ¬ IsNilpotent W) : ¬ P_33 R[X] := by
  intro hP
  apply hWn
  apply isNilpotent_of_isUnit_one_sub
  have hmem : linX W ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) R[X]) := by
    rw [ring_jacobson_matrix, Ideal.mem_matrix]
    intro i j
    refine mem_jacobson_of_coeff_mem hP I hI _ fun k => ?_
    rcases k with _ | k
    · simp [linX_apply, I.zero_mem]
    · rw [linX_apply, coeff_C_mul_X]
      split_ifs
      · exact hW i j
      · exact I.zero_mem
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hmem
  simpa [sub_eq_add_neg] using hmem (-1)

/-- A local ring whose maximal ideal `I` is nil is NI: its nilpotents are exactly `I`. -/
theorem P_33_of_local (I : TwoSidedIdeal R) (hI : ∀ x ∈ I, IsNilpotent x)
    (hloc : ∀ x : R, x ∈ I ∨ IsUnit x) : P_33 R := by
  have hmem : ∀ x : R, IsNilpotent x → x ∈ I := by
    intro x hx
    rcases hloc x with h | h
    · exact h
    · obtain ⟨m, hm⟩ := hx
      have h0 : IsUnit (0 : R) := hm ▸ h.pow m
      have : Subsingleton R := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp h0)
      rw [Subsingleton.elim x 0]
      exact I.zero_mem
  exact ⟨fun a b ha hb => hI _ (I.add_mem (hmem a ha) (hmem b hb)),
    fun a r ha => hI _ (I.mul_mem_left r a (hmem a ha)),
    fun a r ha => hI _ (I.mul_mem_right a r (hmem a ha))⟩

/-- **A NI ring whose polynomial ring is not NI.**  The Köthe counterexample ring
(`R_100110.counterexample_local`). -/
theorem exists_P_33_not_P_33_polynomial :
    ∃ (S : Type u) (_ : Ring S), P_33 S ∧ ¬ P_33 S[X] := by
  obtain ⟨S, _, I, hI, hloc, W, hW, hWn⟩ := R_100110.counterexample_local.{u}
  exact ⟨S, ‹_›, P_33_of_local I hI hloc, not_P_33_polynomial I hI W hW hWn⟩

end R_100110

end DartLean
