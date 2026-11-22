module

public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_165.Dimension
public import DartLean.Slop.Rings.R_112.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Dimensions of `RING_000112` (`ℚ⟨a, b⟩/(a²)`) -/

namespace DartLean

/-! ## `DIM_000001` for `RING_000112`: `ℚ⟨a, b⟩/(a²)` has infinite classical Krull dimension

Every domain quotient of `R = ℚ⟨a, b⟩/(a²)` kills `a`, so the chains of primes have to be found in
non-domain prime quotients.  The one used here is a full matrix ring: with `S = ℚ⟨x, y⟩`,

`R ↠ M₂(S)`,  `a ↦ E₀₁`,  `b ↦ B = [[x, y], [1, 0]]`

is well defined (`E₀₁² = 0`) and surjective: `E₀₁·B = E₀₀`, so all matrix units lie in the image
(`E₁₀ = (1 - E₀₀)·B·E₀₀`), and then `E₀₀BE₀₀ = x·E₀₀`, `E₀₀BE₁₁ = y·E₀₁` put the scalar
matrices `x·1`, `y·1` there too.  Hence `dim R ≥ dim M₂(S) = dim S = ∞`
(`ringClassicalKrullDim_matrix`, `R_165_krullDim_eq`).
-/

namespace R_112

/-- The free algebra `ℚ⟨x, y⟩`. -/
abbrev S : Type := FreeAlgebra ℚ (Fin 2)

/-- `M₂(ℚ⟨x, y⟩)`. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) S

/-- The image of `a`: the matrix unit `E₀₁`. -/
noncomputable def Am : M2 := Matrix.single 0 1 1

/-- The image of `b`: `[[x, y], [1, 0]]`. -/
noncomputable def Bm : M2 := !![FreeAlgebra.ι ℚ 0, FreeAlgebra.ι ℚ 1; 1, 0]

theorem Am_mul_Am : Am * Am = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]

/-- `ℚ⟨a, b⟩ → M₂(ℚ⟨x, y⟩)`, `a ↦ E₀₁`, `b ↦ B`. -/
noncomputable def toMatFree : R_112Free →ₐ[ℚ] M2 := FreeAlgebra.lift ℚ ![Am, Bm]

@[simp] theorem toMatFree_A0 : toMatFree R_112.A0 = Am := by
  simp [toMatFree, R_112.A0, FreeAlgebra.lift_ι_apply]

@[simp] theorem toMatFree_B0 : toMatFree R_112.B0 = Bm := by
  simp [toMatFree, R_112.B0, FreeAlgebra.lift_ι_apply]

/-- The induced map `R_112 → M₂(ℚ⟨x, y⟩)`. -/
noncomputable def toMat : R_112 →ₐ[ℚ] M2 :=
  RingQuot.liftAlgHom ℚ ⟨toMatFree, by
    rintro _ _ ⟨⟩
    rw [map_mul, toMatFree_A0, Am_mul_Am, map_zero]⟩

@[simp] theorem toMat_a : toMat R_112.a = Am := by
  rw [R_112.a, R_112.mk, toMat, RingQuot.liftAlgHom_mkAlgHom_apply]; exact toMatFree_A0

@[simp] theorem toMat_b : toMat R_112.b = Bm := by
  rw [R_112.b, R_112.mk, toMat, RingQuot.liftAlgHom_mkAlgHom_apply]; exact toMatFree_B0

/-- The scalar matrix `s·1`. -/
noncomputable abbrev D (s : S) : M2 := Matrix.diagonal fun _ => s

theorem single_eq_D_mul (i j : Fin 2) (s : S) :
    Matrix.single i j s = D s * Matrix.single i j 1 := by
  ext k l; fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp

theorem toMat_surjective : Function.Surjective toMat := by
  set Rg := toMat.range
  have hA : Am ∈ Rg := ⟨R_112.a, toMat_a⟩
  have hB : Bm ∈ Rg := ⟨R_112.b, toMat_b⟩
  have h00 : Matrix.single 0 0 (1 : S) ∈ Rg := by
    have : Am * Bm = Matrix.single 0 0 (1 : S) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Bm, Matrix.mul_apply, Fin.sum_univ_two]
    exact this ▸ Rg.mul_mem hA hB
  have h01 : Matrix.single 0 1 (1 : S) ∈ Rg := hA
  have h11 : Matrix.single 1 1 (1 : S) ∈ Rg := by
    have : (1 - Matrix.single 0 0 (1 : S) : M2) = Matrix.single 1 1 (1 : S) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact this ▸ Rg.sub_mem Rg.one_mem h00
  have h10 : Matrix.single 1 0 (1 : S) ∈ Rg := by
    have : Matrix.single 1 1 (1 : S) * Bm * Matrix.single 0 0 1 = Matrix.single 1 0 (1 : S) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Bm, Matrix.mul_apply, Fin.sum_univ_two]
    exact this ▸ Rg.mul_mem (Rg.mul_mem h11 hB) h00
  -- the scalars `s` with `s·1` in the image form a subalgebra containing `x`, `y`
  let T : Subalgebra ℚ S :=
    { carrier := {s | D s ∈ Rg}
      mul_mem' := fun {s t} hs ht => by
        have h : D (s * t) = D s * D t := (Matrix.diagonal_mul_diagonal _ _).symm
        change D (s * t) ∈ Rg
        rw [h]; exact Rg.mul_mem hs ht
      add_mem' := fun {s t} hs ht => by
        have h : D (s + t) = D s + D t := (Matrix.diagonal_add _ _).symm
        change D (s + t) ∈ Rg
        rw [h]; exact Rg.add_mem hs ht
      algebraMap_mem' := fun q => by
        change D (algebraMap ℚ S q) ∈ Rg
        have : D (algebraMap ℚ S q) = algebraMap ℚ M2 q := by
          rw [Matrix.algebraMap_eq_diagonal]; rfl
        rw [this]; exact Rg.algebraMap_mem q }
  have hT : T = ⊤ := by
    rw [eq_top_iff, ← FreeAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change D (FreeAlgebra.ι ℚ i) ∈ Rg
    fin_cases i
    · have : D (FreeAlgebra.ι ℚ 0) =
          Matrix.single 0 0 1 * Bm * Matrix.single 0 0 1 +
            Matrix.single 1 0 1 * (Matrix.single 0 0 1 * Bm * Matrix.single 0 0 1) *
              Matrix.single 0 1 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Bm]
      simp only [Fin.zero_eta]
      rw [this]
      exact Rg.add_mem (Rg.mul_mem (Rg.mul_mem h00 hB) h00)
        (Rg.mul_mem (Rg.mul_mem h10 (Rg.mul_mem (Rg.mul_mem h00 hB) h00)) h01)
    · have : D (FreeAlgebra.ι ℚ 1) =
          Matrix.single 0 0 1 * Bm * Matrix.single 1 1 1 * Matrix.single 1 0 1 +
            Matrix.single 1 0 1 * (Matrix.single 0 0 1 * Bm * Matrix.single 1 1 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Bm]
      simp only [Fin.mk_one]
      rw [this]
      exact Rg.add_mem (Rg.mul_mem (Rg.mul_mem (Rg.mul_mem h00 hB) h11) h10)
        (Rg.mul_mem h10 (Rg.mul_mem (Rg.mul_mem h00 hB) h11))
  have hD : ∀ s : S, D s ∈ Rg := fun s => by
    have : s ∈ T := hT ▸ Algebra.mem_top
    exact this
  have hsingle : ∀ (i j : Fin 2) (s : S), Matrix.single i j s ∈ Rg := by
    intro i j s
    rw [single_eq_D_mul]
    refine Rg.mul_mem (hD s) ?_
    fin_cases i <;> fin_cases j
    exacts [h00, h01, h10, h11]
  intro M
  have hM : M ∈ Rg := by
    rw [Matrix.matrix_eq_sum_single M]
    exact Rg.sum_mem fun i _ => Rg.sum_mem fun j _ => hsingle i j (M i j)
  exact hM

end R_112

/-- **`#R_112 = ℵ₀`** (DART `DIM_000003`): countable (`P_149_R_112`) and of characteristic zero (it receives a ring map from `ℚ`). -/
@[dart_ring_fact]
theorem R_112_card_eq : Cardinal.mk R_112 = Cardinal.aleph0 := by
  have : Countable R_112 := P_149_R_112
  exact mk_eq_aleph0_of_ratHom (algebraMap ℚ R_112)

/-- `a ∉ a R a`: the grading `psi` puts `a` in degree `1` and `a u a` in degrees `≥ 2`. -/
theorem R_112_a_mul_mul_a_ne_a (u : R_112) : R_112.a * (u * R_112.a) ≠ R_112.a := by
  intro h
  have h1 := congrArg (fun x => (R_112.psi x).coeff 1) h
  simp only [map_mul, R_112.psi_a] at h1
  rw [show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_monomial_mul,
    ← Polynomial.C_mul_X_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_zero, mul_zero] at h1
  exact R_112.a_ne_zero (by simpa using h1.symm)

/-- **`DIM_000005` for `RING_000112`: weak global dimension `∞`.**  `a² = 0` and the left
annihilator of `a` is `R a` (`R_112.eq_mul_a_of_mul_a_eq_zero`), so `R a ≅ R ⧸ R a` reproduces
itself, and `R ⧸ R a` is not flat since `a ∉ a R a`. -/
@[dart_ring_fact]
theorem R_112_weakGlobalDim_eq : weakGlobalDim R_112 = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_mul_self_eq_zero R_112.a_mul_a
    (fun _ hz => R_112.eq_mul_a_of_mul_a_eq_zero hz) R_112_a_mul_mul_a_ne_a

/-- **`DIM_000004` (left) for `RING_000112`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_112_globalDimension_eq : globalDimension.{0} R_112 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_112_weakGlobalDim_eq

/-- **`DIM_000004` (right) for `RING_000112`: global dimension `∞`**, by the word-reversal
anti-automorphism `R_112 ≃+* R_112ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_112_globalDimension_op_eq : globalDimension.{0} R_112ᵐᵒᵖ = ⊤ := by
  rw [← globalDimension_eq_of_ringEquiv R_112.revEquiv, R_112_globalDimension_eq]

section
/-- **`DIM_000001` for `RING_000112`: infinite classical Krull dimension.**  `R_112` maps onto
`M₂(ℚ⟨x, y⟩)` (`a ↦ E₀₁`, `b ↦ [[x, y], [1, 0]]`), and `dim M₂(ℚ⟨x, y⟩) = dim ℚ⟨x, y⟩ = ∞`. -/
@[dart_ring_fact]
theorem R_112_krullDim_eq : ringClassicalKrullDim R_112 = ⊤ := by
  have h := ringClassicalKrullDim_le_of_surjective
    (R_112.toMat : R_112 →+* R_112.M2) R_112.toMat_surjective
  have h165 : ringClassicalKrullDim (FreeAlgebra ℚ (Fin 2)) = ⊤ := R_165_krullDim_eq
  rw [ringClassicalKrullDim_matrix, h165] at h
  exact top_le_iff.mp h
end

section
@[dart_ring_fact]
theorem R_112_krullDim_op_eq : ringClassicalKrullDim R_112ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]
  exact R_112_krullDim_eq
end

end DartLean
