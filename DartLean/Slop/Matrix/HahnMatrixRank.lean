module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.LinearAlgebra.Matrix.Rank
public import DartLean.Slop.Rings.R_100255.SandwichNormLowerBound

@[expose] public section

/-! # Ranks survive the passage to Laurent series of matrices

For the refutation of `MP_6 P_16` via `B((t))` (`DartLean/Slop/Valuation/HahnSandwich.lean`), the final
certificate is a rank count: if a constant diagonal idempotent `X` is a sum of `m` terms
`α · Y · β` in `(Matrix I I K)((t))`, then `rank X ≤ m · rank Y`. We move to
`Matrix I I (K((t)))` by the entrywise ring hom `hahnMatrixHom` and count ranks over the field
`K((t))`. -/

namespace DartLean

open HahnSeries Finset

section Entry

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- The coefficient of a product, summed over the antidiagonal of any pair of partially
well-ordered sets containing the supports. -/
theorem coeff_mul_of_subset {R : Type*} [NonUnitalNonAssocSemiring R] {x y : HahnSeries Γ R}
    {s t : Set Γ} (hs : s.IsPWO) (ht : t.IsPWO) (hxs : x.support ⊆ s) (hyt : y.support ⊆ t)
    (a : Γ) :
    (x * y).coeff a =
      ∑ ij ∈ Finset.antidiagonal hs ht a, x.coeff ij.fst * y.coeff ij.snd := by
  rw [coeff_mul]
  refine Finset.sum_subset (fun ij hij => ?_) (fun ij _ hij => ?_)
  · rw [Finset.mem_antidiagonal] at hij ⊢
    exact ⟨hxs hij.1, hyt hij.2.1, hij.2.2⟩
  · rw [Finset.mem_antidiagonal] at hij
    by_cases hx : x.coeff ij.fst = 0
    · rw [hx, zero_mul]
    by_cases hy : y.coeff ij.snd = 0
    · rw [hy, mul_zero]
    exact absurd ⟨hx, hy, (Finset.mem_antidiagonal.mp ‹_›).2.2⟩ hij

/-- Coefficientwise application of a ring hom, as a ring hom of Hahn series. -/
noncomputable def hahnMap {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map f
  map_one' := by ext g; simp [coeff_one, apply_ite f]
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext g; simp
  map_add' x y := by ext g; simp

@[simp]
theorem coeff_hahnMap {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (x : HahnSeries Γ R) (g : Γ) : (hahnMap f x).coeff g = f (x.coeff g) := rfl

theorem hahnMap_C {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (r : R) :
    hahnMap (Γ := Γ) f (C r) = C (f r) := by
  ext g
  by_cases h : g = 0 <;> simp [h]

theorem hahnMap_injective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (hahnMap (Γ := Γ) f) := by
  intro x y h
  ext g
  exact hf (by simpa using congrArg (fun z => z.coeff g) h)

end Entry

/-- `nTermSpan` is preserved by ring homs. -/
theorem map_mem_nTermSpan {A A' : Type*} [Ring A] [Ring A'] (f : A →+* A') {m : ℕ} {x P : A}
    (h : x ∈ nTermSpan m P) : f x ∈ nTermSpan m (f P) := by
  obtain ⟨α, β, rfl⟩ := h
  exact ⟨fun k => f (α k), fun k => f (β k), by simp [map_sum, map_mul]⟩

section MatrixHom

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  {I : Type*} [Fintype I] [DecidableEq I] {R : Type*} [Semiring R]

omit [DecidableEq I] in
theorem coeff_mul_apply (x y : HahnSeries Γ (Matrix I I R)) (g : Γ) (i j : I) :
    (x * y).coeff g i j = ∑ c ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support g,
      ∑ l, x.coeff c.1 i l * y.coeff c.2 l j := by
  rw [coeff_mul, Matrix.sum_apply]
  simp only [Matrix.mul_apply]

/-- The entrywise identification `(Matrix I I R)((t)) → Matrix I I (R((t)))`. -/
noncomputable def hahnMatrixHom :
    HahnSeries Γ (Matrix I I R) →+* Matrix I I (HahnSeries Γ R) where
  toFun x := Matrix.of fun i j => x.map (Matrix.entryAddMonoidHom R i j)
  map_one' := by
    ext i j g
    by_cases hij : i = j <;> by_cases hg : g = 0 <;>
      simp [coeff_one, hij, hg, Matrix.one_apply]
  map_mul' x y := by
    ext i j g
    simp only [Matrix.of_apply, map_coeff, Matrix.entryAddMonoidHom_apply, Matrix.mul_apply,
      HahnSeries.coeff_sum]
    rw [coeff_mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_mul_of_subset x.isPWO_support y.isPWO_support
      (fun g hg => by
        simp only [mem_support, map_coeff, Matrix.entryAddMonoidHom_apply] at hg ⊢
        exact fun h => hg (by rw [h]; rfl))
      (fun g hg => by
        simp only [mem_support, map_coeff, Matrix.entryAddMonoidHom_apply] at hg ⊢
        exact fun h => hg (by rw [h]; rfl))]
    rfl
  map_zero' := by ext i j g; simp
  map_add' x y := by ext i j g; simp

@[simp]
theorem coeff_hahnMatrixHom (x : HahnSeries Γ (Matrix I I R)) (i j : I) (g : Γ) :
    (hahnMatrixHom x i j).coeff g = x.coeff g i j := rfl

theorem hahnMatrixHom_C_diagonal (w : I → R) :
    hahnMatrixHom (Γ := Γ) (C (Matrix.diagonal w)) = Matrix.diagonal (fun i => C (w i)) := by
  ext i j g
  rw [coeff_hahnMatrixHom]
  by_cases hij : i = j <;> by_cases hg : g = 0 <;> simp [hij, hg]

end MatrixHom

section Rank

/-- Subadditivity of rank. -/
theorem _root_.Matrix.rank_add_le' {I J : Type*} [Finite J] {F : Type*} [Field F]
    (A B : Matrix I J F) : (A + B).rank ≤ A.rank + B.rank := by
  simp only [Matrix.rank]
  have : Module.Finite F (Submodule.span F (Set.range A.col)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  have : Module.Finite F (Submodule.span F (Set.range B.col)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.mem_sup.mpr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩,
    B.col j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I]


omit [Fintype I] [DecidableEq I] in
theorem rank_sum_le [Finite I] {F : Type*} [Field F] {ι : Type*} (s : Finset ι) (A : ι → Matrix I I F) :
    (∑ k ∈ s, A k).rank ≤ ∑ k ∈ s, (A k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le' _ _).trans (by omega)

/-- A sum of `m` terms `α k * D * β k` has rank at most `m * rank D`. -/
theorem rank_le_of_mem_nTermSpan {F : Type*} [Field F] {m : ℕ} {X D : Matrix I I F}
    (h : X ∈ nTermSpan m D) : X.rank ≤ m * D.rank := by
  obtain ⟨α, β, rfl⟩ := h
  refine (rank_sum_le _ _).trans ?_
  calc ∑ k, (α k * D * β k).rank ≤ ∑ _k : Fin m, D.rank :=
        Finset.sum_le_sum fun k _ =>
          (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ = m * D.rank := by simp

/-- For a diagonal matrix over a field, the number of nonzero diagonal entries is the rank. -/
theorem card_ne_zero_eq_rank_diagonal {K : Type*} [Field K] [DecidableEq K] (w : I → K) :
    Fintype.card {i // w i ≠ 0} = (Matrix.diagonal w).rank :=
  (Matrix.rank_diagonal w).symm

/-- **Rank certificate in `(Matrix I I K)((t))`.** If the constant diagonal `C (diagonal wX)` is a
sum of `m` terms `α * C (diagonal wY) * β`, then `#supp wX ≤ m * #supp wY`. -/
theorem card_le_of_C_diagonal_mem_nTermSpan {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {wX wY : I → K}
    (h : (C (Matrix.diagonal wX) : HahnSeries ℤ (Matrix I I K)) ∈
      nTermSpan m (C (Matrix.diagonal wY))) :
    Fintype.card {i // wX i ≠ 0} ≤ m * Fintype.card {i // wY i ≠ 0} := by
  classical
  have h' := map_mem_nTermSpan hahnMatrixHom h
  rw [hahnMatrixHom_C_diagonal, hahnMatrixHom_C_diagonal] at h'
  have hr := rank_le_of_mem_nTermSpan h'
  rw [Matrix.rank_diagonal, Matrix.rank_diagonal] at hr
  have hc : ∀ w : I → K, Fintype.card {i // (C (w i) : HahnSeries ℤ K) ≠ 0} =
      Fintype.card {i // w i ≠ 0} := fun w =>
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      rw [Ne, Ne, ← C_zero, C_injective.eq_iff])
  rwa [hc, hc] at hr

/-- **Rank certificate in a product of matrix algebras.** For `G = ∀ s, Matrix (I s) (I s) K`,
membership of `C X` in `nTermSpan m (C Y)` in `G((t))`, with `X`, `Y` blockwise diagonal, gives
the rank inequality in every block. -/
theorem card_le_of_C_pi_diagonal_mem_nTermSpan {K : Type*} [Field K] [DecidableEq K] {S : Type*}
    {J : S → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] {m : ℕ}
    {wX wY : ∀ s, J s → K}
    (h : (C (fun s => Matrix.diagonal (wX s)) : HahnSeries ℤ (∀ s, Matrix (J s) (J s) K)) ∈
      nTermSpan m (C (fun s => Matrix.diagonal (wY s)))) (s : S) :
    Fintype.card {i // wX s i ≠ 0} ≤ m * Fintype.card {i // wY s i ≠ 0} := by
  have h' := map_mem_nTermSpan (hahnMap (Γ := ℤ) (Pi.evalRingHom
    (fun s => Matrix (J s) (J s) K) s)) h
  rw [hahnMap_C, hahnMap_C] at h'
  exact card_le_of_C_diagonal_mem_nTermSpan h'

end Rank

end DartLean
