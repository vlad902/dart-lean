module

public import DartLean.Slop.Rings.R_56.ExistentiallyClosed
public import DartLean.Slop.Rings.R_56.RescoVDomain
public import DartLean.Slop.FreeAlgebra.MatrixHNN

@[expose] public section

/-! # Existentially closed skew fields have the conjugacy property

P. M. Cohn, *Skew Fields: Theory of General Division Rings*, CUP 1995, **Theorem 8.3.2** (via
Lemma 5.5.4 and Theorem 5.5.5): over a skew field `K` existentially closed over a central subfield
`k`, any two totally transcendental `n × n` matrices are conjugate (indeed each is conjugate to
`a Iₙ` for any `a ∈ K` transcendental over `k`).  This is the input to R. Resco, *Division rings
and V-domains*, Proc. Amer. Math. Soc. **99** (1987) 427–431, **Corollary** (Resco cites Cohn,
*The similarity reduction of matrices over a skewfield*, Math. Z. **132** (1973) 151–163,
pp. 161–162).

Proof: `DartLean.exists_matrix_conj` (`DartLean/Slop/FreeAlgebra/MatrixHNN.lean`) gives an extension skew
field `L ⊇ K` and `γ ∈ GLₙ(L)` with `γ α = β γ`. It uses the tensor ring on
`D^{1×n} ⊗_{F(x)} D^{n×1}` and its universal field of fractions, not Cohn's coproduct. The
equations `γ α = β γ`, `γ δ = 1`, `δ γ = 1` (in the `2n²` entries of `γ` and `δ`) are a finite
system over `K` that is solvable in `L`, so it is solvable in `K`. -/

namespace DartLean

universe u

namespace ECConj

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] {n : ℕ}

/-- Unknowns: the entries of `γ` and of `δ`. -/
abbrev Var (n : ℕ) : Type := Fin (n * n + n * n)

/-- The unknown `γ_{ij}`. -/
def gi (i j : Fin n) : Var n := Fin.castAdd (n * n) (finProdFinEquiv (i, j))

/-- The unknown `δ_{ij}`. -/
def di (i j : Fin n) : Var n := Fin.natAdd (n * n) (finProdFinEquiv (i, j))

variable (F D) in
/-- The matrix of unknowns `γ`. -/
noncomputable def Gm : Matrix (Fin n) (Fin n) (FreeAlgebra F (D ⊕ Var n)) :=
  Matrix.of fun i j => FreeAlgebra.ι F (Sum.inr (gi i j))

variable (F D) in
/-- The matrix of unknowns `δ`. -/
noncomputable def Dm : Matrix (Fin n) (Fin n) (FreeAlgebra F (D ⊕ Var n)) :=
  Matrix.of fun i j => FreeAlgebra.ι F (Sum.inr (di i j))

variable (F) in
/-- A matrix of constants. -/
noncomputable def cm (A : Matrix (Fin n) (Fin n) D) :
    Matrix (Fin n) (Fin n) (FreeAlgebra F (D ⊕ Var n)) :=
  A.map fun d => FreeAlgebra.ι F (Sum.inl d)

open Classical in
variable (F) in
/-- The system `γ α - β γ = 0`, `γ δ - 1 = 0`, `δ γ - 1 = 0`. -/
noncomputable def sys (α β : Matrix (Fin n) (Fin n) D) : Finset (FreeAlgebra F (D ⊕ Var n)) :=
  Finset.univ.image (fun ij : Fin n × Fin n => (Gm F D * cm F α - cm F β * Gm F D :
      Matrix (Fin n) (Fin n) (FreeAlgebra F (D ⊕ Var n))) ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin n × Fin n => (Gm F D * Dm F D - 1 :
      Matrix (Fin n) (Fin n) (FreeAlgebra F (D ⊕ Var n))) ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin n × Fin n => (Dm F D * Gm F D - 1 :
      Matrix (Fin n) (Fin n) (FreeAlgebra F (D ⊕ Var n))) ij.1 ij.2)

theorem sys_eval {E : Type u} [Ring E] [Algebra F E] (ι : D →ₐ[F] E) (x : Var n → E)
    (α β : Matrix (Fin n) (Fin n) D) :
    (∀ p ∈ sys F α β, FreeAlgebra.lift F (Sum.elim ι x) p = 0) ↔
      ((Matrix.of fun i j => x (gi i j)) * α.map ι = β.map ι * Matrix.of fun i j => x (gi i j)) ∧
      (Matrix.of fun i j => x (gi i j)) * (Matrix.of fun i j => x (di i j)) = 1 ∧
      (Matrix.of fun i j => x (di i j)) * (Matrix.of fun i j => x (gi i j)) = 1 := by
  set φ : FreeAlgebra F (D ⊕ Var n) →+* E := (FreeAlgebra.lift F (Sum.elim ι x)).toRingHom
  have hG : (Gm F D).map φ = Matrix.of fun i j => x (gi i j) := by
    ext i j; simp [φ, Gm]
  have hD : (Dm F D).map φ = Matrix.of fun i j => x (di i j) := by
    ext i j; simp [φ, Dm]
  have hC : ∀ A : Matrix (Fin n) (Fin n) D, (cm F A).map φ = A.map ι := by
    intro A; ext i j; simp [φ, cm]
  have hzero : ∀ A : Matrix (Fin n) (Fin n) (FreeAlgebra F (D ⊕ Var n)),
      (∀ i j, φ (A i j) = 0) ↔ A.map φ = 0 := by
    intro A
    constructor
    · intro h; ext i j; exact h i j
    · intro h i j; exact congrFun (congrFun h i) j
  have h1 := hzero (Gm F D * cm F α - cm F β * Gm F D)
  have h2 := hzero (Gm F D * Dm F D - 1)
  have h3 := hzero (Dm F D * Gm F D - 1)
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, hG, hC, hC, sub_eq_zero] at h1
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, hG, hD, Matrix.map_one _ (map_zero φ) (map_one φ),
    sub_eq_zero] at h2
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, hG, hD, Matrix.map_one _ (map_zero φ) (map_one φ),
    sub_eq_zero] at h3
  rw [← h1, ← h2, ← h3]
  classical
  simp only [sys, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · intro h
    exact ⟨fun i j => h _ (Or.inl (Or.inl ⟨i, j, rfl⟩)), fun i j => h _ (Or.inl (Or.inr ⟨i, j, rfl⟩)),
      fun i j => h _ (Or.inr ⟨i, j, rfl⟩)⟩
  · rintro ⟨ha, hb, hc⟩ p ((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩)
    · exact ha i j
    · exact hb i j
    · exact hc i j

end ECConj

open ECConj in
/-- **Cohn, *Skew Fields*, Th. 8.3.2**: an existentially closed skew field has the conjugacy
property. -/
theorem isExistentiallyClosed_hasConjugacyProperty {F D : Type u} [Field F] [DivisionRing D]
    [Algebra F D] (h : IsExistentiallyClosed F D) : HasConjugacyProperty F D := by
  intro n α β hα hβ
  obtain ⟨L, _, _, e, γ, hγ, hrel⟩ := exists_matrix_conj α β hα hβ
  let x : Var n → L := Fin.addCases
    (fun k => γ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun k => (↑hγ.unit⁻¹ : Matrix (Fin n) (Fin n) L) (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm k).2)
  have hxg : (Matrix.of fun i j => x (gi i j)) = γ := by
    ext i j; simp only [Matrix.of_apply, x, gi, Fin.addCases_left, Equiv.symm_apply_apply]
  have hxd : (Matrix.of fun i j => x (di i j)) = ↑hγ.unit⁻¹ := by
    ext i j; simp only [Matrix.of_apply, x, di, Fin.addCases_right, Equiv.symm_apply_apply]
  obtain ⟨y, hy⟩ := h (n * n + n * n) (sys F α β) ⟨L, inferInstance, inferInstance, e, x, by
    rw [sys_eval, hxg, hxd]
    exact ⟨hrel, hγ.mul_val_inv, hγ.val_inv_mul⟩⟩
  have hy' := (sys_eval (AlgHom.id F D) y α β).1 hy
  simp only [AlgHom.coe_id, Matrix.map_id] at hy'
  obtain ⟨h1, h2, h3⟩ := hy'
  exact ⟨_, ⟨⟨_, _, h2, h3⟩, rfl⟩, h1⟩

end DartLean
