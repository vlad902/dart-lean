module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The colon condition: independence of the fractions `1 / (1 - λ z)`

Let `T → K'` be an algebra over a commutative ring, `z ∈ K'`, and `Lₘ = T + T z + ⋯ + T z^{m-1}`
(`NormalGoldman.Lt z m`).  Assume the *colon condition* `(L_s : L_{s+1}) ⊆ T`
(`NormalGoldman.Colon z s`).  If `λ₁, …, λ_s ∈ Tˣ` have pairwise unit differences and
`Σ tᵢ ∏_{j ≠ i} (1 - λⱼ z) = t ∏ⱼ (1 - λⱼ z)`, then every `tᵢ` is a multiple of `1 - λᵢ z` by an
element of `T` (`NormalGoldman.exists_eq_one_sub_mul_mul_of_colon`).  When `1 - λᵢ z` is invertible this says
`Σ tᵢ/(1 - λᵢ z) ∈ T ⟹ tᵢ/(1 - λᵢ z) ∈ T` for every `i`.

Proof: `P(X) = Σ tᵢ ∏_{j≠i}(1 - λⱼX) - t ∏ⱼ(1 - λⱼX)` has degree `≤ s` and `P(z) = 0`, so
`P = (X - z) Q` over `K'`.  Each coefficient `Q_j` satisfies `Q_j L_{s+1} ⊆ L_s` (Horner, using
`P(z) = 0` for the high powers), so `Q_j ∈ T` by the colon condition.  Evaluating at `λᵢ⁻¹`
gives `tᵢ εᵢ = (λᵢ⁻¹ - z) Q(λᵢ⁻¹)` with `εᵢ = ∏_{j≠i}(1 - λⱼ/λᵢ)` a unit.
-/

namespace DartLean

namespace NormalGoldman

open Polynomial

variable {T K' : Type*} [CommRing T] [CommRing K'] [Algebra T K']

/-- `Lt z m = T·1 + T·z + ⋯ + T·z^{m-1}`. -/
def Lt (T : Type*) [CommRing T] {K' : Type*} [CommRing K'] [Algebra T K'] (z : K') (m : ℕ) :
    Submodule T K' :=
  Submodule.span T (Set.range fun i : Fin m => z ^ (i : ℕ))

theorem pow_mem_Lt (z : K') {i m : ℕ} (h : i < m) : z ^ i ∈ Lt T z m :=
  Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

theorem algebraMap_mem_Lt (z : K') (c : T) {m : ℕ} (h : 0 < m) : algebraMap T K' c ∈ Lt T z m := by
  rw [Algebra.algebraMap_eq_smul_one, ← pow_zero z]
  exact Submodule.smul_mem _ _ (pow_mem_Lt z h)

theorem Lt_mono (z : K') {m n : ℕ} (h : m ≤ n) : Lt T z m ≤ Lt T z n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact pow_mem_Lt z (lt_of_lt_of_le i.isLt h)

theorem pow_mul_mem_Lt (z : K') {m : ℕ} (l : ℕ) {x : K'} (hx : x ∈ Lt T z m) :
    z ^ l * x ∈ Lt T z (m + l) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [← pow_add]
    exact pow_mem_Lt z (by omega)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- The colon condition `(L_s :_{K'} L_{s+1}) ⊆ T`. -/
def Colon (T : Type*) [CommRing T] {K' : Type*} [CommRing K'] [Algebra T K'] (z : K') (s : ℕ) :
    Prop :=
  ∀ x : K', (∀ l ≤ s, x * z ^ l ∈ Lt T z s) → x ∈ Set.range (algebraMap T K')

theorem natDegree_one_sub_C_mul_X_le (c : T) : (1 - C c * X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_one]; exact Nat.zero_le 1)
    ((natDegree_C_mul_le c X).trans natDegree_X_le))

theorem natDegree_prod_one_sub_le {ι : Type*} (S : Finset ι) (μ : ι → T) :
    (∏ j ∈ S, (1 - C (μ j) * X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (natDegree_mul_le).trans ?_
    have := natDegree_one_sub_C_mul_X_le (μ a)
    omega

/-- Independence of the fractions `tᵢ / (1 - λᵢ z)`, denominator-free form. -/
theorem exists_eq_one_sub_mul_mul_of_colon {s : ℕ} (μ : Fin s → T) (hμ : ∀ i, IsUnit (μ i))
    (hdiff : ∀ i j, i ≠ j → IsUnit (μ i - μ j)) (z : K') (hcol : Colon T z s)
    (t : Fin s → T) (t₀ : T)
    (hrel : ∑ i, algebraMap T K' (t i) *
        ∏ j ∈ Finset.univ.erase i, (1 - algebraMap T K' (μ j) * z) =
      algebraMap T K' t₀ * ∏ j, (1 - algebraMap T K' (μ j) * z)) (i : Fin s) :
    ∃ g : T, algebraMap T K' (t i) = (1 - algebraMap T K' (μ i) * z) * algebraMap T K' g := by
  classical
  set f := algebraMap T K' with hf
  -- the polynomial `P`
  set P : T[X] := ∑ i, C (t i) * ∏ j ∈ Finset.univ.erase i, (1 - C (μ j) * X) -
    C t₀ * ∏ j, (1 - C (μ j) * X) with hP
  have hdeg : P.natDegree ≤ s := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sum_le _ _).trans (Finset.fold_max_le _ |>.mpr ⟨Nat.zero_le _, ?_⟩)
      intro i _
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_one_sub_le _ _).trans ?_)
      simp
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_one_sub_le _ _).trans ?_)
      simp
  set P' := P.map f with hP'
  have hroot : P'.IsRoot z := by
    simp only [IsRoot, hP', hP, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_prod, map_C, Polynomial.map_one, Polynomial.map_X, eval_sub, eval_finsetSum,
      eval_mul, eval_C, eval_prod, eval_one, eval_X, eval_sub]
    rw [hrel, sub_self]
  set Q := P' /ₘ (X - C z) with hQ
  have hPQ : P' = Q * (X - C z) := by
    rw [mul_comm]; exact ((mul_divByMonic_eq_iff_isRoot).mpr hroot).symm
  -- coefficient relations
  have hrec : ∀ k, P'.coeff (k + 1) = Q.coeff k - Q.coeff (k + 1) * z := by
    intro k; rw [hPQ, coeff_mul_X_sub_C]
  have hrec0 : P'.coeff 0 = - (Q.coeff 0 * z) := by
    rw [hPQ, mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C]; ring
  have hPc : ∀ k, P'.coeff k = f (P.coeff k) := fun k => coeff_map _ _
  have hQdeg : ∀ k, s ≤ k → Q.coeff k = 0 := by
    have hm : ∀ m k, s ≤ k → Q.natDegree + 1 ≤ k + m → Q.coeff k = 0 := by
      intro m
      induction m with
      | zero => intro k _ hk; exact coeff_eq_zero_of_natDegree_lt (by omega)
      | succ m ih =>
        intro k hsk hk
        have h1 := hrec k
        have hP0 : P'.coeff (k + 1) = 0 := by
          rw [hPc, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
        rw [ih (k + 1) (by omega) (by omega), zero_mul, sub_zero] at h1
        rw [← h1, hP0]
    exact fun k hk => hm (Q.natDegree + 1) k hk (by omega)
  -- (A) downward
  have hA : ∀ n, n ≤ s → Q.coeff (s - n) ∈ Lt T z n := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.sub_zero, hQdeg s le_rfl]; exact zero_mem _
    | succ n ih =>
      intro hn
      have hk : s - (n + 1) + 1 = s - n := by omega
      have h1 := hrec (s - (n + 1))
      rw [hk] at h1
      have : Q.coeff (s - (n + 1)) = P'.coeff (s - n) + z ^ 1 * Q.coeff (s - n) := by
        rw [h1]; ring
      rw [this]
      refine add_mem ?_ ?_
      · rw [hPc]; exact algebraMap_mem_Lt z _ (by omega)
      · exact pow_mul_mem_Lt z 1 (ih (by omega))
  -- (B) upward
  have hB : ∀ j, z ^ (j + 1) * Q.coeff j ∈ Lt T z (j + 1) := by
    intro j
    induction j with
    | zero =>
      have : z ^ (0 + 1) * Q.coeff 0 = f (-P.coeff 0) := by
        rw [map_neg, ← hPc, hrec0]; ring
      rw [this]; exact algebraMap_mem_Lt z _ (by omega)
    | succ j ih =>
      have : z ^ (j + 1 + 1) * Q.coeff (j + 1) =
          z ^ (j + 1) * Q.coeff j - f (P.coeff (j + 1)) * z ^ (j + 1) := by
        rw [← hPc, hrec j, pow_succ]; ring
      rw [this]
      refine sub_mem (Lt_mono z (by omega) ih) ?_
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ (pow_mem_Lt z (by omega))
  have hQT : ∀ j, Q.coeff j ∈ Set.range f := by
    intro j
    refine hcol _ fun l hl => ?_
    by_cases hjs : s ≤ j
    · rw [hQdeg j hjs, zero_mul]; exact zero_mem _
    push Not at hjs
    by_cases hlj : l ≤ j
    · have h := pow_mul_mem_Lt (T := T) z l (hA (s - j) (by omega))
      rw [Nat.sub_sub_self hjs.le] at h
      rw [mul_comm]
      exact Lt_mono z (by omega) h
    · have h := pow_mul_mem_Lt (T := T) z (l - (j + 1)) (hB j)
      have he : z ^ (l - (j + 1)) * (z ^ (j + 1) * Q.coeff j) = Q.coeff j * z ^ l := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), mul_comm]
      rw [he] at h
      exact Lt_mono z (by omega) h
  -- lift `Q` to `T[X]`
  obtain ⟨Qt, hQt⟩ := (lifts_iff_coeff_lifts Q).mpr hQT
  -- evaluate at `c = μ i⁻¹`
  obtain ⟨u, hu⟩ := hμ i
  set c : T := ↑u⁻¹ with hc
  have hcμ : c * μ i = 1 := by rw [hc, ← hu]; simp
  have heval : f (P.eval c) = (f c - z) * f (Qt.eval c) := by
    have h1 : P'.eval (f c) = f (P.eval c) := by rw [hP']; exact eval_map_apply f c
    have h2 : Q.eval (f c) = f (Qt.eval c) := by rw [← hQt]; exact eval_map_apply f c
    rw [← h1, ← h2, hPQ, eval_mul, eval_sub, eval_X, eval_C, mul_comm]
  -- `P(c) = tᵢ εᵢ`
  set ε : T := ∏ j ∈ Finset.univ.erase i, (1 - μ j * c) with hε
  have hPeval : P.eval c = t i * ε := by
    have hzero : ∀ i' ≠ i, ∏ j ∈ Finset.univ.erase i', (1 - μ j * c) = 0 := by
      intro i' hi'
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi', Finset.mem_univ _⟩)
        (by rw [mul_comm, hcμ, sub_self])
    have hall : ∏ j, (1 - μ j * c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mul_comm, hcμ, sub_self])
    simp only [hP, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_one, eval_X]
    rw [hall, mul_zero, sub_zero, Finset.sum_eq_single i (fun i' _ hi' => by rw [hzero i' hi',
      mul_zero]) (by simp)]
  have hεu : IsUnit ε := by
    refine IsUnit.prod_iff.mpr fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have : 1 - μ j * c = (μ i - μ j) * c := by linear_combination (-1 : T) * hcμ
    rw [this]
    exact (hdiff i j hji.symm).mul (by rw [hc]; exact Units.isUnit _)
  obtain ⟨v, hv⟩ := hεu
  refine ⟨↑v⁻¹ * c * Qt.eval c, ?_⟩
  have key : f (t i) * f ε = (1 - f (μ i) * z) * f (c * Qt.eval c) := by
    rw [← map_mul, ← hPeval, heval, map_mul]
    have : f c * f (μ i) = 1 := by rw [← map_mul, hcμ, map_one]
    linear_combination (z * f (Qt.eval c)) * this
  have hvv : f ε * f ↑v⁻¹ = 1 := by rw [← map_mul, ← hv]; simp
  calc f (t i) = f (t i) * f ε * f ↑v⁻¹ := by rw [mul_assoc, hvv, mul_one]
    _ = (1 - f (μ i) * z) * f (↑v⁻¹ * c * Qt.eval c) := by
      rw [key]; simp only [map_mul]; ring

end NormalGoldman

end DartLean
