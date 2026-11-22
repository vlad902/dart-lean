module

public import DartLean.Slop.NCAdicCompletion.Noetherian
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.Polynomial.Div

/-! # A Noetherian ring whose completion is not left Noetherian

`T = T₂(K[X])` (upper triangular `2 × 2` matrices over `K[X]`, `K` a countable field) is left and
right Noetherian (module-finite over the central Noetherian subring `K[X]`). For the two-sided
ideal `I = [[0, K[X]], [0, (X)]]` one has `Iⁿ⁺¹ ⊆ [[0, (Xⁿ)], [0, (Xⁿ⁺¹)]]` (`pow_succ_le_J`) and
`[[0, Xᵏ p], [0, 0]] ∈ Iᵏ⁺¹` (`off_mem_pow`), so `T ⧸ Iⁿ⁺¹ = [[K[X], K[X]/(Xⁿ)], [0, K[X]/(Xⁿ⁺¹)]]`
and `T̂ = [[K[X], K⟦X⟧], [0, K⟦X⟧]]`. Its left ideal `[[0, K⟦X⟧], [0, 0]]` is a `K[X]`-module via
the corner, and `K⟦X⟧` is not finitely generated over `K[X]` (uncountable vs. countable), so `T̂`
is **not left Noetherian**: `not_isNoetherianRing_completion`. `I` fails the left Artin–Rees
property (`I K = 0` for `K = [[0, K[X]], [0, 0]]`, but `Iⁿ ∩ K ≠ 0`), matching McConnell's
AR-hypothesis for positive results (J. C. McConnell, "I-adic completions of noncommutative rings",
Israel J. Math. 32 (1979) 305–310). -/

@[expose] public section

open Polynomial

namespace DartLean

namespace R_100243

universe u

variable (K : Type u) [Field K]

/-- Upper triangular `2 × 2` matrices over `K[X]`. -/
def T2 : Subalgebra K[X] (Matrix (Fin 2) (Fin 2) K[X]) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq]
    rw [Matrix.algebraMap_matrix_apply]
    simp

variable {K}

theorem mul_val (a b : T2 K) (i j : Fin 2) : (a * b).val i j = ∑ k, a.val i k * b.val k j := by
  rw [Subalgebra.coe_mul, Matrix.mul_apply]

theorem low (a : T2 K) : a.val 1 0 = 0 := a.property

theorem mul00 (a b : T2 K) : (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by
  rw [mul_val, Fin.sum_univ_two, low b, mul_zero, add_zero]

theorem mul01 (a b : T2 K) : (a * b).val 0 1 = a.val 0 0 * b.val 0 1 + a.val 0 1 * b.val 1 1 := by
  rw [mul_val, Fin.sum_univ_two]

theorem mul11 (a b : T2 K) : (a * b).val 1 1 = a.val 1 1 * b.val 1 1 := by
  rw [mul_val, Fin.sum_univ_two, low a, zero_mul, zero_add]

theorem ext' {a b : T2 K} (h00 : a.val 0 0 = b.val 0 0) (h01 : a.val 0 1 = b.val 0 1)
    (h11 : a.val 1 1 = b.val 1 1) : a = b := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact (low a).trans (low b).symm
  · exact h11

/-- `I = [[0, K[X]], [0, (X)]]`. -/
def I : Ideal (T2 K) where
  carrier := {M | M.val 0 0 = 0 ∧ X ∣ M.val 1 1}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simpa using dvd_add ha.2 hb.2⟩
  zero_mem' := ⟨rfl, dvd_zero _⟩
  smul_mem' c M hM := by
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, mul00, hM.1, mul_zero]
    · rw [smul_eq_mul, mul11]; exact dvd_mul_of_dvd_right hM.2 _

instance : (I (K := K)).IsTwoSided := ⟨fun b hM ↦ ⟨by rw [mul00, hM.1, zero_mul], by
    rw [mul11]; exact dvd_mul_of_dvd_left hM.2 _⟩⟩

theorem I_ne_top : (I : Ideal (T2 K)) ≠ ⊤ := fun h ↦ by
  have : (1 : T2 K) ∈ (I : Ideal (T2 K)) := h ▸ Submodule.mem_top
  exact one_ne_zero this.1

/-- Upper bound for `I ^ (n + 1)`: `[[0, (Xⁿ)], [0, (Xⁿ⁺¹)]]`. -/
def J (n : ℕ) : Ideal (T2 K) where
  carrier := {M | M.val 0 0 = 0 ∧ X ^ n ∣ M.val 0 1 ∧ X ^ (n + 1) ∣ M.val 1 1}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simpa using dvd_add ha.2.1 hb.2.1,
    by simpa using dvd_add ha.2.2 hb.2.2⟩
  zero_mem' := ⟨rfl, dvd_zero _, dvd_zero _⟩
  smul_mem' c M hM := by
    refine ⟨?_, ?_, ?_⟩
    · rw [smul_eq_mul, mul00, hM.1, mul_zero]
    · rw [smul_eq_mul, mul01]
      exact dvd_add (dvd_mul_of_dvd_right hM.2.1 _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow X (Nat.le_succ n)).trans hM.2.2) _)
    · rw [smul_eq_mul, mul11]; exact dvd_mul_of_dvd_right hM.2.2 _

theorem pow_succ_le_J : ∀ n : ℕ, (I : Ideal (T2 K)) ^ (n + 1) ≤ J n
  | 0 => by
    rw [zero_add, Submodule.pow_one]
    intro M hM
    exact ⟨hM.1, by rw [pow_zero]; exact one_dvd _, by rw [zero_add, pow_one]; exact hM.2⟩
  | n + 1 => by
    rw [Submodule.pow_succ]
    refine (Ideal.mul_mono_left (pow_succ_le_J n)).trans (Submodule.mul_le.mpr fun a ha b hb ↦ ?_)
    refine ⟨by rw [mul00, ha.1, zero_mul], ?_, ?_⟩
    · rw [mul01, ha.1, zero_mul, zero_add, pow_succ]
      exact mul_dvd_mul ha.2.1 hb.2
    · rw [mul11, pow_succ]
      exact mul_dvd_mul ha.2.2 hb.2

/-- The off-diagonal element `[[0, p], [0, 0]]`. -/
noncomputable def off (p : K[X]) : T2 K := ⟨!![0, p; 0, 0], rfl⟩

@[simp] theorem off00 (p : K[X]) : (off p).val 0 0 = 0 := rfl
@[simp] theorem off01 (p : K[X]) : (off p).val 0 1 = p := rfl
@[simp] theorem off11 (p : K[X]) : (off p).val 1 1 = 0 := rfl

theorem off_sub (p q : K[X]) : off (p - q) = off p - off q :=
  ext' (by simp) (by simp) (by simp)

/-- The diagonal element `[[0, 0], [0, X]]`. -/
noncomputable def dX : T2 K := ⟨!![0, 0; 0, X], rfl⟩

theorem off_mem_pow (p : K[X]) : ∀ k : ℕ, off (X ^ k * p) ∈ (I : Ideal (T2 K)) ^ (k + 1)
  | 0 => by
    rw [zero_add, Submodule.pow_one]
    exact ⟨rfl, dvd_zero _⟩
  | k + 1 => by
    have h : off (X ^ (k + 1) * p) = off (X ^ k * p) * dX := by
      refine ext' ?_ ?_ ?_
      · rw [mul00]; simp
      · rw [mul01]; simp [dX]; ring
      · rw [mul11]; simp
    rw [h, Submodule.pow_succ]
    exact Submodule.mul_mem_mul (off_mem_pow p k) ⟨rfl, by simp [dX]⟩

/-- The corner idempotent `[[1, 0], [0, 0]]`. -/
noncomputable def e : T2 K := ⟨!![1, 0; 0, 0], rfl⟩

theorem e_idem : IsIdempotentElem (e : T2 K) :=
  ext' (by rw [mul00]; simp [e]) (by rw [mul01]; simp [e]) (by rw [mul11]; simp [e])

theorem one_sub_mul_mul_e (r : T2 K) : (1 - e) * r * e = 0 :=
  ext' (by rw [mul00, mul00]; simp [e]) (by rw [mul01, mul01, mul00]; simp [e])
    (by rw [mul11, mul11]; simp [e])

theorem e_mul_mul_e (r : T2 K) (hr : r ∈ (I : Ideal (T2 K))) : e * r * e = 0 :=
  ext' (by rw [mul00, mul00, hr.1]; simp) (by rw [mul01, mul01, mul00, hr.1]; simp [e])
    (by rw [mul11, mul11]; simp [e])

theorem e_mul_off_mul (p : K[X]) : e * off p * (1 - e) = off p :=
  ext' (by rw [mul00, mul00]; simp [e]) (by rw [mul01, mul01, mul00]; simp [e])
    (by rw [mul11, mul11]; simp [e])

/-- **`T₂(K[X])` is left Noetherian**: it is a finite module over the Noetherian ring `K[X]`. -/
theorem isNoetherianRing : IsNoetherianRing (T2 K) := by
  have : IsNoetherian K[X] (Matrix (Fin 2) (Fin 2) K[X]) :=
    inferInstanceAs (IsNoetherian K[X] (Fin 2 → Fin 2 → K[X]))
  have : IsNoetherian K[X] (Subalgebra.toSubmodule (T2 K)) := inferInstance
  have : IsNoetherian K[X] (T2 K) := this
  exact isNoetherian_of_tower K[X] this

instance [Countable K] : Countable (T2 K) := by
  have : Countable K[X] :=
    Function.Injective.countable (f := fun p : K[X] ↦ (p : AddMonoidAlgebra K ℕ))
      Function.injective_id
  have : Countable (Matrix (Fin 2) (Fin 2) K[X]) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → K[X]))
  infer_instance

open _root_.NCAdicCompletion

/-- The psum sums `Σ_{i < n, i ∈ s} Xⁱ`, placed off-diagonally. -/
noncomputable def psum (s : Set ℕ) (n : ℕ) : T2 K := by
  classical
  exact off (∑ i ∈ Finset.range n, monomial i (if i ∈ s then (1 : K) else 0))

theorem partial_cauchy (s : Set ℕ) :
    ∀ m n, m ≤ n → psum s n - psum s m ∈ (I : Ideal (T2 K)) ^ m := by
  classical
  refine Chain.cauchy_of_succ (I := (I : Ideal (T2 K))) fun k ↦ ?_
  rw [psum, psum, ← off_sub, Finset.sum_range_succ, add_sub_cancel_left,
    ← C_mul_X_pow_eq_monomial, mul_comm]
  exact Ideal.pow_le_pow_right (Nat.le_succ k) (off_mem_pow _ k)

/-- The element `Σ_{i ∈ s} Xⁱ` of the off-diagonal corner `K⟦X⟧` of the completion. -/
noncomputable def elem (s : Set ℕ) : NCAdicCompletion (I : Ideal (T2 K)) (T2 K) :=
  Chain.ofCauchy _ (psum s) (partial_cauchy s)

theorem e_mul_psum (s : Set ℕ) (n : ℕ) : e * psum (K := K) s n * (1 - e) = psum s n := by
  unfold psum
  exact e_mul_off_mul _

theorem elem_mem (s : Set ℕ) :
    ofRingHom (I : Ideal (T2 K)) e * elem (K := K) s * (1 - ofRingHom (I : Ideal (T2 K)) e) =
      elem s := by
  have hs : (1 : NCAdicCompletion (I : Ideal (T2 K)) (T2 K)) - ofRingHom (I : Ideal (T2 K)) e =
      ofRingHom (I : Ideal (T2 K)) (1 - e) := by
    rw [map_sub, map_one]
  rw [hs]
  exact Chain.ofRingHom_mul_ofCauchy_mul _ _ _ _ _ (e_mul_psum s)

theorem elem_injective : Function.Injective (elem (K := K)) := by
  classical
  intro s s' h
  ext k
  have hk : psum s (k + 2) - psum s' (k + 2) ∈ (I : Ideal (T2 K)) ^ (k + 2) :=
    (Chain.mk_eq_mk_iff _).mp (congrArg (fun z ↦ z.val (k + 2)) h)
  have hd := (pow_succ_le_J (k + 1) hk).2.1
  rw [psum, psum, ← off_sub, off01, Polynomial.X_pow_dvd_iff] at hd
  have hc := hd k (by omega)
  simp only [coeff_sub, finsetSum_coeff, coeff_monomial, Finsupp.single_apply] at hc
  simp only [Finset.sum_ite_eq', Finset.mem_range, show k < k + 2 by omega, ite_true] at hc
  by_cases h1 : k ∈ s <;> by_cases h2 : k ∈ s' <;> simp_all

/-- **The completion `T̂` of `T₂(K[X])` at `I` is not left Noetherian.** -/
theorem not_isNoetherianRing_completion [Countable K] :
    ¬ IsNoetherianRing (NCAdicCompletion (I : Ideal (T2 K)) (T2 K)) := by
  refine not_isNoetherianRing_of_corner (I : Ideal (T2 K)) e_idem one_sub_mul_mul_e e_mul_mul_e fun hc ↦ ?_
  have : Countable (Set ℕ) := Function.Injective.countable
    (f := fun s : Set ℕ ↦ (⟨elem (K := K) s, elem_mem s⟩ :
      {z : NCAdicCompletion (I : Ideal (T2 K)) (T2 K) //
        ofRingHom (I : Ideal (T2 K)) e * z * (1 - ofRingHom (I : Ideal (T2 K)) e) = z}))
    fun s s' h ↦ elem_injective (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end R_100243

end DartLean
