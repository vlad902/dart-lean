module

public import DartLean.Slop.OreExtension.OrePolyCompanion
public import Mathlib.Algebra.Field.Subfield.Defs

@[expose] public section

namespace DartLean.R_100115.Adjoin

universe u

/-! # `R_100115`: adjoining the solution of one linear `(σ, δ)`-system (Section 4)

Section 4 of the write-up: for `T = T_f` (`OrePoly.Companion.T`) the iterates `Tⁱ(x₀)` of a vector
whose entries form a `σ`-fixed `δ`-chain `x₀, x₁ = δ x₀, …` are `Σ_{j ≤ i} x_j N_{i,j}`
(`iterate_T_eq_sum`), so `g(T)(x₀) = e` once `x_m = ζ` (`evalT_eq`, Proposition 4.3).  The matrices
`N_{i,j}` only depend on `σ, δ` on a stable subfield containing the entries of `C` (`Nmat_congr`).
-/

open DartLean.OrePoly DartLean.OrePoly.Companion

variable {U : Type u} [DivisionRing U] {σ : U →+* U} (δ : OreDerivation U σ)

/-! ## Section 4: adjoining the solution of one equation -/

section Adjoining

variable {n : ℕ}

theorem T_add (C : Matrix (Fin n) (Fin n) U) (v w : Fin n → U) :
    T δ C (v + w) = T δ C v + T δ C w := by
  ext j
  simp only [T_apply, Pi.add_apply, OreDerivation.map_add]
  rw [show σ ∘ (v + w) = σ ∘ v + σ ∘ w by ext; simp, Matrix.add_vecMul]
  simp only [Pi.add_apply]
  abel

@[simp] theorem T_zero (C : Matrix (Fin n) (Fin n) U) : T δ C 0 = 0 := by
  ext j
  simp [T_apply, show σ ∘ (0 : Fin n → U) = 0 by ext; simp]

theorem T_sum (C : Matrix (Fin n) (Fin n) U) {ι : Type*} (s : Finset ι) (v : ι → Fin n → U) :
    T δ C (∑ i ∈ s, v i) = ∑ i ∈ s, T δ C (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, T_add, ih]

theorem OreDerivation_map_sum {ι : Type*} (s : Finset ι) (a : ι → U) :
    δ (∑ i ∈ s, a i) = ∑ i ∈ s, δ (a i) :=
  map_sum δ.toAddMonoidHom a s

/-- **Lemma 4.1**: if `σ(v) = v` then `T(vN) = v(σ(N)C + δ(N)) + δ(v)N`. -/
theorem T_vecMul (C : Matrix (Fin n) (Fin n) U) (v : Fin n → U) (hv : σ ∘ v = v)
    (N : Matrix (Fin n) (Fin n) U) :
    T δ C (Matrix.vecMul v N)
      = Matrix.vecMul v (N.map σ * C + N.map δ) + Matrix.vecMul (δ ∘ v) N := by
  -- `σ(vN) = σ(v)σ(N) = vσ(N)`
  have h1 : σ ∘ Matrix.vecMul v N = Matrix.vecMul v (N.map σ) := by
    ext j
    rw [Function.comp_apply, RingHom.map_vecMul, hv]
  -- `δ(vN) = σ(v)δ(N) + δ(v)N = vδ(N) + δ(v)N`, entrywise Leibniz
  have h2 : δ ∘ Matrix.vecMul v N = Matrix.vecMul v (N.map δ) + Matrix.vecMul (δ ∘ v) N := by
    ext j
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.map_apply,
      OreDerivation_map_sum, OreDerivation.leibniz, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show σ (v l) = v l from congrFun hv l]
  unfold T
  rw [h1, h2, Matrix.vecMul_vecMul, Matrix.vecMul_add, add_assoc]

/-- The matrices `N_{i,j}` of §4: `N_{0,0} = I`, `N_{0,j+1} = 0`, and
`N_{i+1,j} = σ(N_{i,j})C + δ(N_{i,j}) + N_{i,j-1}` (with `N_{i,-1} = 0`). -/
noncomputable def Nmat (C : Matrix (Fin n) (Fin n) U) : ℕ → ℕ → Matrix (Fin n) (Fin n) U
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => (Nmat C i 0).map σ * C + (Nmat C i 0).map δ
  | i + 1, j + 1 => (Nmat C i (j + 1)).map σ * C + (Nmat C i (j + 1)).map δ + Nmat C i j

variable (C : Matrix (Fin n) (Fin n) U)

@[simp] theorem Nmat_zero_zero : Nmat δ C 0 0 = 1 := by rw [Nmat]
@[simp] theorem Nmat_zero_succ (j : ℕ) : Nmat δ C 0 (j + 1) = 0 := by rw [Nmat]
theorem Nmat_succ_zero (i : ℕ) :
    Nmat δ C (i + 1) 0 = (Nmat δ C i 0).map σ * C + (Nmat δ C i 0).map δ := by rw [Nmat]
theorem Nmat_succ_succ (i j : ℕ) :
    Nmat δ C (i + 1) (j + 1)
      = (Nmat δ C i (j + 1)).map σ * C + (Nmat δ C i (j + 1)).map δ + Nmat δ C i j := by
  rw [Nmat]

@[simp] theorem map_zero_σ : (0 : Matrix (Fin n) (Fin n) U).map σ = 0 :=
  Matrix.map_zero _ (map_zero σ)
@[simp] theorem map_zero_δ : (0 : Matrix (Fin n) (Fin n) U).map δ = 0 :=
  Matrix.map_zero _ δ.map_zero

/-- `N_{i,j} = 0` for `j > i` (§4, convention `N_{i,i+1} = 0`). -/
theorem Nmat_eq_zero_of_lt : ∀ {i j : ℕ}, i < j → Nmat δ C i j = 0
  | 0, j + 1, _ => Nmat_zero_succ δ C j
  | i + 1, j + 1, h => by
    rw [Nmat_succ_succ, Nmat_eq_zero_of_lt (by omega), Nmat_eq_zero_of_lt (by omega)]
    simp

/-- `N_{i,i} = I` (§4). -/
theorem Nmat_diag : ∀ i : ℕ, Nmat δ C i i = 1
  | 0 => Nmat_zero_zero δ C
  | i + 1 => by
    rw [Nmat_succ_succ, Nmat_eq_zero_of_lt δ C (Nat.lt_succ_self i), Nmat_diag i]
    simp

/-- **Lemma 4.2**: if `σ(x_j) = x_j` and `δ(x_j) = x_{j+1}` for `j < m`, then
`Tⁱ(x₀) = Σ_{j ≤ i} x_j N_{i,j}` for `i ≤ m`.  (Here `x_m` is part of the family `x`, and the
hypothesis `δ(x_{m-1}) = x_m` plays the role of the paper's definition `x_m := δ(x_{m-1})`.) -/
theorem iterate_T_eq_sum (x : ℕ → Fin n → U) (m : ℕ) (hσ : ∀ j < m, σ ∘ x j = x j)
    (hδ : ∀ j < m, δ ∘ x j = x (j + 1)) :
    ∀ i ≤ m, (T δ C)^[i] (x 0) = ∑ j ∈ Finset.range (i + 1), Matrix.vecMul (x j) (Nmat δ C i j) := by
  intro i hi
  induction i with
  | zero => simp [Matrix.vecMul_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), T_sum]
    have step : ∀ j ∈ Finset.range (i + 1), T δ C (Matrix.vecMul (x j) (Nmat δ C i j))
        = Matrix.vecMul (x j) ((Nmat δ C i j).map σ * C + (Nmat δ C i j).map δ)
          + Matrix.vecMul (x (j + 1)) (Nmat δ C i j) := by
      intro j hj
      have hj : j < m := by simp at hj; omega
      rw [T_vecMul δ C (x j) (hσ j hj), hδ j hj]
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib]
    have hA : ∑ j ∈ Finset.range (i + 1),
          Matrix.vecMul (x j) ((Nmat δ C i j).map σ * C + (Nmat δ C i j).map δ)
        = ∑ j ∈ Finset.range (i + 1 + 1),
          Matrix.vecMul (x j) ((Nmat δ C i j).map σ * C + (Nmat δ C i j).map δ) := by
      rw [Finset.sum_range_succ _ (i + 1), Nmat_eq_zero_of_lt δ C (Nat.lt_succ_self i)]
      simp
    rw [hA, Finset.sum_range_succ' _ (i + 1),
      Finset.sum_range_succ' (fun j => Matrix.vecMul (x j) (Nmat δ C (i + 1) j)) (i + 1)]
    simp only [Nmat_succ_succ, Nmat_succ_zero, Matrix.vecMul_add, Finset.sum_add_distrib]
    abel

/-- The paper's `Φ = Σ_{i ≤ m} gᵢ Σ_{j ≤ min(i, m-1)} x_j N_{i,j}` (Proposition 4.3). -/
noncomputable def Phi (g : OrePoly δ) (x : ℕ → Fin n → U) : Fin n → U :=
  ∑ i ∈ Finset.range (natDegree δ g + 1), coeff δ g i •
    ∑ j ∈ Finset.range (min i (natDegree δ g - 1) + 1), Matrix.vecMul (x j) (Nmat δ C i j)

/-- The paper's `ζ = g_m⁻¹ (e - Φ)` (Proposition 4.3, with `e₁` generalized to `e`). -/
noncomputable def zeta (g : OrePoly δ) (x : ℕ → Fin n → U) (e : Fin n → U) : Fin n → U :=
  (leadingCoeff δ g)⁻¹ • (e - Phi δ C g x)

/-- `Φ` only reads `x_j` for `j ≤ m - 1` (so `ζ` is defined before `x_m`, Proposition 4.3). -/
theorem Phi_congr (g : OrePoly δ) (hg : 0 < natDegree δ g) {x x' : ℕ → Fin n → U}
    (h : ∀ j < natDegree δ g, x j = x' j) : Phi δ C g x = Phi δ C g x' := by
  unfold Phi
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (by simp at hj; omega)]

theorem zeta_congr (g : OrePoly δ) (hg : 0 < natDegree δ g) {x x' : ℕ → Fin n → U}
    (h : ∀ j < natDegree δ g, x j = x' j) (e : Fin n → U) :
    zeta δ C g x e = zeta δ C g x' e := by
  unfold zeta
  rw [Phi_congr δ C g hg h]

/-- **Proposition 4.3** (algebraic core): if `x₀, …, x_{m-1}` are `σ`-fixed with
`δ(x_j) = x_{j+1}`, and `x_m = δ(x_{m-1})` equals `ζ = g_m⁻¹(e - Φ)`, then `g(T)(x₀) = e`. -/
theorem evalT_eq (g : OrePoly δ) (hg : 0 < natDegree δ g) (x : ℕ → Fin n → U) (e : Fin n → U)
    (hσ : ∀ j < natDegree δ g, σ ∘ x j = x j)
    (hδ : ∀ j < natDegree δ g, δ ∘ x j = x (j + 1))
    (hζ : x (natDegree δ g) = zeta δ C g x e) :
    evalT δ C g (x 0) = e := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hlc : coeff δ g (natDegree δ g) ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero δ hg0
  -- by Lemma 4.2, `g(T)(x₀) = Σ_{i ≤ m} gᵢ Σ_{j ≤ i} x_j N_{i,j}`
  have h1 : ∀ i ∈ Finset.range (natDegree δ g + 1), coeff δ g i • (T δ C)^[i] (x 0)
      = coeff δ g i • ∑ j ∈ Finset.range (i + 1), Matrix.vecMul (x j) (Nmat δ C i j) := by
    intro i hi
    rw [iterate_T_eq_sum δ C x (natDegree δ g) hσ hδ i (by simp at hi; omega)]
  -- the terms with `j ≤ m - 1` make up `Φ`
  have hPhi : Phi δ C g x
      = ∑ i ∈ Finset.range (natDegree δ g), coeff δ g i •
          ∑ j ∈ Finset.range (i + 1), Matrix.vecMul (x j) (Nmat δ C i j)
        + coeff δ g (natDegree δ g) •
          ∑ j ∈ Finset.range (natDegree δ g), Matrix.vecMul (x j) (Nmat δ C (natDegree δ g) j) := by
    unfold Phi
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [min_eq_left (by simp at hi; omega)]
    · rw [min_eq_right (by omega), Nat.sub_add_cancel hg]
  unfold evalT
  rw [Finset.sum_congr rfl h1, Finset.sum_range_succ, Finset.sum_range_succ (fun j => _), Nmat_diag,
    Matrix.vecMul_one, hζ, zeta, coeff_natDegree, smul_add, smul_smul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero δ hg0), one_smul]
  rw [coeff_natDegree] at hPhi
  rw [hPhi]
  abel

/-! ### `N_{i,j}` depends only on `C` and on `σ, δ` restricted to the entries' subfield (§4) -/

theorem step_mem (L : Subfield U) (hC : ∀ i j, C i j ∈ L) (hL : ∀ u ∈ L, σ u ∈ L ∧ δ u ∈ L)
    {M : Matrix (Fin n) (Fin n) U} (hM : ∀ a b, M a b ∈ L) (a b : Fin n) :
    (M.map σ * C + M.map δ) a b ∈ L := by
  rw [Matrix.add_apply, Matrix.mul_apply]
  refine L.add_mem (L.sum_mem fun l _ => L.mul_mem ?_ (hC l b)) ?_
  · exact (hL _ (hM a l)).1
  · exact (hL _ (hM a b)).2

/-- All entries of `N_{i,j}` lie in any subfield `L` containing the entries of `C` and stable
under `σ, δ` (§4: the `N_{i,j}` are matrices over `K`). -/
theorem Nmat_mem (L : Subfield U) (hC : ∀ i j, C i j ∈ L) (hL : ∀ u ∈ L, σ u ∈ L ∧ δ u ∈ L) :
    ∀ i j a b, Nmat δ C i j a b ∈ L
  | 0, 0, a, b => by
    rw [Nmat_zero_zero, Matrix.one_apply]
    split_ifs
    · exact L.one_mem
    · exact L.zero_mem
  | 0, j + 1, a, b => by rw [Nmat_zero_succ]; exact L.zero_mem
  | i + 1, 0, a, b => by
    rw [Nmat_succ_zero]
    exact step_mem δ C L hC hL (Nmat_mem L hC hL i 0) a b
  | i + 1, j + 1, a, b => by
    rw [Nmat_succ_succ, Matrix.add_apply]
    exact L.add_mem (step_mem δ C L hC hL (Nmat_mem L hC hL i (j + 1)) a b)
      (Nmat_mem L hC hL i j a b)

/-- The remark after the definition of `N_{i,j}` (§4): `N_{i,j}` depends only on `C` and on
`σ, δ` restricted to a subfield `L` containing the entries of `C` and stable under `σ, δ`. -/
theorem Nmat_congr {σ' : U →+* U} (δ' : OreDerivation U σ') (L : Subfield U)
    (hC : ∀ i j, C i j ∈ L) (hL : ∀ u ∈ L, σ u ∈ L ∧ δ u ∈ L)
    (hagree : ∀ u ∈ L, σ u = σ' u ∧ δ u = δ' u) : ∀ i j, Nmat δ C i j = Nmat δ' C i j := by
  have hmap : ∀ i j, (Nmat δ C i j).map σ = (Nmat δ C i j).map σ' ∧
      (Nmat δ C i j).map δ = (Nmat δ C i j).map δ' := fun i j =>
    ⟨Matrix.ext fun a b => (hagree _ (Nmat_mem δ C L hC hL i j a b)).1,
      Matrix.ext fun a b => (hagree _ (Nmat_mem δ C L hC hL i j a b)).2⟩
  intro i
  induction i with
  | zero => intro j; cases j <;> simp
  | succ i ih =>
    intro j
    cases j with
    | zero => rw [Nmat_succ_zero, Nmat_succ_zero, (hmap i 0).1, (hmap i 0).2, ih 0]
    | succ j =>
      rw [Nmat_succ_succ, Nmat_succ_succ, (hmap i (j + 1)).1, (hmap i (j + 1)).2, ih (j + 1), ih j]

end Adjoining

/-- The entries of the companion matrix `C_f` lie in any subfield containing the coefficients
of `f` (§2.1, §4: `C_f ∈ M_n(K)`). -/
theorem companion_mem (f : OrePoly δ) (L : Subfield U) (hf : ∀ i, coeff δ f i ∈ L) :
    ∀ i j, companion δ f i j ∈ L := by
  intro i j
  rw [companion_apply]
  split_ifs
  · exact L.one_mem
  · exact L.zero_mem
  · exact L.neg_mem (hf j)

end DartLean.R_100115.Adjoin
