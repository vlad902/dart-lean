module

public import Mathlib.LinearAlgebra.Center
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace DartLean

namespace SterT54

/-! # The normal form of a non-scalar matrix over a field (Šter 2014, proof of Theorem 5.4)

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38,
pp. 29–32.  For non-scalar `α ∈ M_k(K)` pick `v` with `v, αv` independent and let `r ≥ 2` be
maximal with `v, αv, …, α^{r−1}v` independent; extend by `v₁, …, v_s` (`s = k − r`) to a basis.
In that basis `α` becomes `β = [[C, β₂], [0, β₃]]` with `C` the `r × r` companion block (ones on
the subdiagonal, arbitrary last column): `IsHessNormal r 1 β`.

Šter then twists the transition matrix by `π = diag(1, …, 1, det(μ)⁻¹)` to get determinant `1`
(so that it lifts to `GL_k(S)`, Proposition 4.4).  When `r < k` this does not touch the
companion block; when `r = k` it turns the last subdiagonal entry into `det μ`.  Šter's
Case 1.2 (`det μ ∉ F⟦X⟧`, handled with his Lemma 5.2) is avoided here: rescaling the cyclic
vector `v ↦ Xᵐ v` multiplies `det μ` by `X^{mk}` without changing `β`, so `det μ` can always be
taken in `F⟦X⟧` (Case 1.1, Lemma 5.1).
-/

open Matrix

/-- **The shape of `μ⁻¹ α μ`.**  Columns `j < r − 1` are the unit vectors `e_{j+1}`, except that the
entry in the last row (`i = k − 1`) is `b` instead of `1` (this only happens when `r = k`); the
block below the first `r` columns (rows `≥ r`, columns `< r`) is zero.  Column `r − 1` (rows
`< r`) and all columns `≥ r` are arbitrary. -/
def IsHessNormal {K : Type*} [Zero K] [One K] {k : ℕ} (r : ℕ) (b : K)
    (β : Matrix (Fin k) (Fin k) K) : Prop :=
  (∀ i j : Fin k, j.val + 1 < r →
      β i j = if i.val = j.val + 1 then (if i.val + 1 = k then b else 1) else 0) ∧
    (∀ i j : Fin k, j.val < r → r ≤ i.val → β i j = 0)

section Cyclic

variable {K : Type*} [Field K] {k : ℕ}

/-- A non-scalar matrix has a vector `v` with `v, αv` independent. -/
theorem exists_linearIndependent_pair (α : Matrix (Fin k) (Fin k) K)
    (hα : ∀ c : K, α ≠ Matrix.scalar (Fin k) c) :
    ∃ v : Fin k → K, LinearIndependent K ![v, α *ᵥ v] := by
  by_contra h
  obtain ⟨a, ha⟩ := (Matrix.toLin' α).exists_eq_smul_id_of_forall_notLinearIndependent
    (fun v hv => h ⟨v, by simpa [Matrix.mulVecLin_apply] using hv⟩)
  apply hα a
  have := congrArg LinearMap.toMatrix' ha
  rw [Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin] at this
  rw [this]
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Pi.single_apply]

/-- The maximal Krylov chain `v, αv, …, α^{r−1}v` (`r ≥ 2`); if `r < k` then `α^r v` lies in its
span. -/
theorem exists_maximal_krylov (α : Matrix (Fin k) (Fin k) K) (v : Fin k → K)
    (hv : LinearIndependent K ![v, α *ᵥ v]) :
    ∃ r, 2 ≤ r ∧ r ≤ k ∧ LinearIndependent K (fun i : Fin r => (α ^ (i : ℕ)) *ᵥ v) ∧
      (r < k → (α ^ r) *ᵥ v ∈
        Submodule.span K (Set.range fun i : Fin r => (α ^ (i : ℕ)) *ᵥ v)) := by
  classical
  set P : ℕ → Prop := fun m => LinearIndependent K (fun i : Fin m => (α ^ (i : ℕ)) *ᵥ v) with hP
  have hP2 : P 2 := by
    have : (fun i : Fin 2 => (α ^ (i : ℕ)) *ᵥ v) = ![v, α *ᵥ v] := by
      funext i; fin_cases i <;> simp
    rw [hP]; simp only; rw [this]; exact hv
  have hk2 : 2 ≤ k := by
    have := hP2.fintype_card_le_finrank
    simpa using this
  refine ⟨Nat.findGreatest P k, Nat.le_findGreatest hk2 hP2, Nat.findGreatest_le k,
    Nat.findGreatest_spec hk2 hP2, fun hlt => ?_⟩
  have hnot : ¬ P (Nat.findGreatest P k + 1) :=
    Nat.findGreatest_is_greatest (P := P) (n := k) (by omega) (by omega)
  have hsnoc : (fun i : Fin (Nat.findGreatest P k + 1) => (α ^ (i : ℕ)) *ᵥ v) =
      Fin.snoc (fun i : Fin (Nat.findGreatest P k) => (α ^ (i : ℕ)) *ᵥ v)
        ((α ^ Nat.findGreatest P k) *ᵥ v) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  by_contra hmem
  apply hnot
  rw [hP]; simp only; rw [hsnoc]
  exact linearIndependent_finSnoc.2 ⟨Nat.findGreatest_spec hk2 hP2, hmem⟩

/-- Extend an independent family `u : Fin r → Kᵏ` to an independent family `Fin k → Kᵏ` whose
first `r` members are `u`. -/
theorem exists_linearIndependent_extend {r : ℕ} (u : Fin r → (Fin k → K))
    (hu : LinearIndependent K u) (hrk : r ≤ k) :
    ∃ b : Fin k → (Fin k → K), LinearIndependent K b ∧ ∀ i : Fin r, b ⟨i, by omega⟩ = u i := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range u))
  have hfr : Module.finrank K W' = k - r := by
    have := Submodule.finrank_add_eq_of_isCompl hW'
    rw [finrank_span_eq_card hu, Module.finrank_fin_fun, Fintype.card_fin] at this
    omega
  let bW := Module.finBasisOfFinrankEq K W' hfr
  let w : Fin (k - r) → (Fin k → K) := fun j => (bW j : Fin k → K)
  have hw : LinearIndependent K w := bW.linearIndependent.map' W'.subtype (Submodule.ker_subtype _)
  have hc : LinearIndependent K (Sum.elim u w) := by
    refine hu.sum_type hw ?_
    have : Submodule.span K (Set.range w) = W' := by
      rw [show Set.range w = W'.subtype '' Set.range bW by ext; simp [w]]
      rw [Submodule.span_image, bW.span_eq, Submodule.map_subtype_top]
    rw [this]; exact hW'.disjoint
  set σ : Fin r ⊕ Fin (k - r) ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨Sum.elim u w ∘ σ.symm, hc.comp _ σ.symm.injective, fun i => ?_⟩
  have : σ.symm ⟨i, by omega⟩ = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [this]

/-- The matrix with columns `b` conjugates `α` into `IsHessNormal r 1` form when `b` starts with
the Krylov chain `v, …, α^{r−1}v` and (if `r < k`) `α^r v` is in its span. -/
theorem isHessNormal_of_krylov {r : ℕ} (hrk : r ≤ k) (α : Matrix (Fin k) (Fin k) K)
    (v : Fin k → K) (b : Fin k → (Fin k → K)) (hb : LinearIndependent K b)
    (hbu : ∀ i : Fin k, i.val < r → b i = (α ^ i.val) *ᵥ v)
    (hmax : r < k → (α ^ r) *ᵥ v ∈
      Submodule.span K (Set.range fun i : Fin r => (α ^ (i : ℕ)) *ᵥ v)) :
    IsUnit (Matrix.of fun a j => b j a).det ∧
      IsHessNormal r 1
        ((Matrix.of fun a j => b j a)⁻¹ * α * (Matrix.of fun a j => b j a)) := by
  classical
  set μ : Matrix (Fin k) (Fin k) K := Matrix.of fun a j => b j a with hμ
  have hcol : ∀ j, μ.col j = b j := fun j => rfl
  have hμu : IsUnit μ := linearIndependent_col_iff_isUnit.1 (by
    have : μ.col = b := funext hcol
    rw [this]; exact hb)
  have hdet : IsUnit μ.det := (Matrix.isUnit_iff_isUnit_det μ).1 hμu
  refine ⟨hdet, ?_⟩
  set β := μ⁻¹ * α * μ with hβ
  have hμβ : μ * β = α * μ := by
    rw [hβ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hinj : Function.Injective μ.mulVec := mulVec_injective_iff_isUnit.2 hμu
  have hcolβ : ∀ j, μ *ᵥ (fun i => β i j) = α *ᵥ b j := by
    intro j
    have h1 : μ *ᵥ (fun i => β i j) = (μ * β).col j := by
      ext a; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, hμβ]
    ext a; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hμ]
  have hstep : ∀ j : Fin k, (hj : j.val + 1 < r) → α *ᵥ b j = b ⟨j.val + 1, by omega⟩ := by
    intro j hj
    rw [hbu j (by omega), hbu _ (show j.val + 1 < r from hj), Matrix.mulVec_mulVec, ← pow_succ']
  have hspan : ∀ j : Fin k, j.val < r → ∃ c : Fin k → K, (∀ i : Fin k, r ≤ i.val → c i = 0) ∧
      α *ᵥ b j = μ *ᵥ c := by
    intro j hj
    by_cases hj1 : j.val + 1 < r
    · refine ⟨Pi.single ⟨j.val + 1, by omega⟩ 1, fun i hi => ?_, ?_⟩
      · rw [Pi.single_apply, ite_eq_right_iff]
        intro h; have := congrArg Fin.val h; simp at this; omega
      · rw [hstep j hj1, mulVec_single_one]; rfl
    · by_cases hrk' : r < k
      swap
      · exact ⟨μ⁻¹ *ᵥ (α *ᵥ b j), fun i hi => absurd i.isLt (by omega), by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩
      have hmem := hmax hrk'
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨fun i => if h : i.val < r then c ⟨i.val, h⟩ else 0,
        fun i hi => by simp [not_lt.2 hi], ?_⟩
      rw [hbu j hj, Matrix.mulVec_mulVec, ← pow_succ', show j.val + 1 = r by omega, ← hc]
      rw [Matrix.mulVec_eq_sum]
      have hz : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          i ∉ (Finset.univ : Finset (Fin r)).map (Fin.castLEEmb hrk) →
          MulOpposite.op (if h : (i : ℕ) < r then c ⟨↑i, h⟩ else 0) • μᵀ i = 0 := by
        intro i _ hi
        have : ¬ (i : ℕ) < r := fun h =>
          hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [this]
      rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ((Fin.castLEEmb hrk l : Fin k) : ℕ) < r := by simp
      rw [dite_eq_left_of_eq_true (eq_true hl)]
      ext a
      simp only [Fin.castLEEmb_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, hμ,
        Matrix.of_apply]
      rw [hbu (Fin.castLE hrk l) (by simp)]
      simp [mul_comm]
  constructor
  · intro i j hj
    have := hinj ((hcolβ j).trans (by rw [hstep j hj, ← hcol, ← mulVec_single_one]))
    have := congrFun this i
    rw [this, Pi.single_apply]
    by_cases h : i.val = j.val + 1
    · rw [ite_eq_left (Fin.ext h), ite_eq_left h]; split_ifs <;> rfl
    · rw [ite_eq_right (fun e => h (by rw [e])), ite_eq_right h]
  · intro i j hj hi
    obtain ⟨c, hc0, hc⟩ := hspan j hj
    have := congrFun (hinj ((hcolβ j).trans hc)) i
    rw [this, hc0 i hi]

end Cyclic

/-- **Cyclic-block normal form over any field** (Šter, p. 29): a non-scalar `α` is similar to a
matrix in `IsHessNormal r 1` form for some `2 ≤ r ≤ k`. -/
theorem exists_isHessNormal {K : Type*} [Field K] {k : ℕ} (α : Matrix (Fin k) (Fin k) K)
    (hα : ∀ c : K, α ≠ Matrix.scalar (Fin k) c) :
    ∃ r, 2 ≤ r ∧ r ≤ k ∧ ∃ μ : Matrix (Fin k) (Fin k) K, IsUnit μ.det ∧
      IsHessNormal r 1 (μ⁻¹ * α * μ) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_pair α hα
  obtain ⟨r, hr2, hrk, hind, hmax⟩ := exists_maximal_krylov α v hv
  obtain ⟨b, hb, hbu⟩ := exists_linearIndependent_extend _ hind hrk
  refine ⟨r, hr2, hrk, _, isHessNormal_of_krylov hrk α v b hb (fun i hi => ?_) hmax⟩
  rw [show i = ⟨(⟨i.val, hi⟩ : Fin r), by omega⟩ from rfl, hbu]

/-- **The determinant-one normal form over `F((X))`** (Šter, Cases 1.1 and 2): the transition
matrix can be taken of determinant `1`, at the price of the last subdiagonal entry becoming a
nonzero power series `b` (no negative coefficients) when `r = k`. -/
theorem exists_isHessNormal_det_eq_one {F : Type*} [Field F] {k : ℕ}
    (α : Matrix (Fin k) (Fin k) (LaurentSeries F))
    (hα : ∀ c : LaurentSeries F, α ≠ Matrix.scalar (Fin k) c) :
    ∃ r, 2 ≤ r ∧ r ≤ k ∧ ∃ μ : Matrix (Fin k) (Fin k) (LaurentSeries F), μ.det = 1 ∧
      ∃ b : LaurentSeries F, (∀ n : ℤ, n < 0 → b.coeff n = 0) ∧ b ≠ 0 ∧
        IsHessNormal r b (μ⁻¹ * α * μ) := by
  classical
  obtain ⟨r, hr2, hrk, μ0, hdet0, hβ0⟩ := exists_isHessNormal α hα
  set δ := μ0.det with hδ
  have hδ0 : δ ≠ 0 := hdet0.ne_zero
  -- rescale by `c = X^N`, `N = |ord δ|`, so that `b = c^k δ` is a power series
  set N : ℤ := ((δ.order).natAbs : ℤ) with hN
  set c : LaurentSeries F := HahnSeries.single N 1 with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact HahnSeries.single_ne_zero one_ne_zero
  set b : LaurentSeries F := c ^ k * δ with hb
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ hc0) hδ0
  have hbPS : ∀ n : ℤ, n < 0 → b.coeff n = 0 := by
    intro n hn
    rw [hb, hc, HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul]
    · rw [one_mul]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      have hk : 1 ≤ k := by omega
      simp only [nsmul_eq_mul]
      have hN0 : 0 ≤ N := by rw [hN]; omega
      have hNo : -N ≤ δ.order := by rw [hN]; omega
      have : N ≤ (k : ℤ) * N := by nlinarith
      omega
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  set d : Fin k → LaurentSeries F := Function.update 1 last b with hd
  set e : Fin k → LaurentSeries F := Function.update 1 last b⁻¹ with he
  have hde : ∀ x, e x * d x = 1 := by
    intro x
    by_cases hx : x = last
    · subst hx; simp [hd, he, inv_mul_cancel₀ hb0]
    · simp [hd, he, Function.update_of_ne hx]
  set μ : Matrix (Fin k) (Fin k) (LaurentSeries F) := (c • μ0) * Matrix.diagonal e with hμ
  have hdetμ : μ.det = 1 := by
    rw [hμ, Matrix.det_mul, Matrix.det_smul, Matrix.det_diagonal, Fintype.card_fin, ← hδ]
    have : ∏ x, e x = b⁻¹ := by
      rw [he, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp
    rw [this, ← hb, mul_inv_cancel₀ hb0]
  have hμunit : IsUnit μ.det := by rw [hdetμ]; exact isUnit_one
  set X : Matrix (Fin k) (Fin k) (LaurentSeries F) :=
    Matrix.diagonal d * (μ0⁻¹ * α * μ0) * Matrix.diagonal e with hX
  have hμ0β : μ0 * (μ0⁻¹ * α * μ0) = α * μ0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet0, Matrix.one_mul]
  have hμX : μ * X = α * μ := by
    have hed : Matrix.diagonal e * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext x; exact hde x
    calc μ * X = c • (μ0 * (Matrix.diagonal e * Matrix.diagonal d) * (μ0⁻¹ * α * μ0)
          * Matrix.diagonal e) := by
          rw [hμ, hX]
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = α * μ := by
          rw [hed, Matrix.mul_one, hμ0β, hμ, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hβ : μ⁻¹ * α * μ = X := by
    rw [Matrix.mul_assoc, ← hμX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hμunit,
      Matrix.one_mul]
  refine ⟨r, hr2, hrk, μ, hdetμ, b, hbPS, hb0, ?_, ?_⟩
  · intro i j hj
    rw [hβ, hX, Matrix.mul_diagonal, Matrix.diagonal_mul, hβ0.1 i j hj]
    have hjl : j ≠ last := fun h => by rw [h] at hj; simp [hlast] at hj; omega
    rw [he, Function.update_of_ne hjl, Pi.one_apply, mul_one]
    by_cases hil : i = last
    · have hi1 : i.val + 1 = k := by rw [hil]; simp [hlast]; omega
      rw [hd, hil, Function.update_self]
      simp only [hil, hlast] at *
      split_ifs <;> simp_all
    · have hi1 : i.val + 1 ≠ k := fun h => hil (Fin.ext (by simp [hlast]; omega))
      rw [hd, Function.update_of_ne hil, Pi.one_apply, one_mul]
      split_ifs <;> simp_all
  · intro i j hj hi
    rw [hβ, hX, Matrix.mul_diagonal, Matrix.diagonal_mul, hβ0.2 i j hj hi, mul_zero, zero_mul]

end SterT54

end DartLean
