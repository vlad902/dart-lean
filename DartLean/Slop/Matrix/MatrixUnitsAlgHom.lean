module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.Algebra.Algebra.Bilinear
public import TauCeti.Data.Matrix.Lift

@[expose] public section

/-! # Algebra maps out of matrix algebras from systems of matrix units

A family `u i j` in a `k`-algebra `S` with `u i j * u j' l = [j = j'] u i l` defines the
`k`-linear map `M ↦ Σ M i j • u i j`, which is multiplicative (`MatrixUnits.lin_mul`); with
`Σ u i i = 1` it is an algebra map `Mₙ(k) → S` (`MatrixUnits.algHom`), and two mutually orthogonal
systems with `Σ u i i + Σ v i i = 1` give an algebra map `Mₙ(k) × Mₘ(k) → S`
(`MatrixUnits.algHomProd`).
-/

namespace DartLean

namespace MatrixUnits

variable {k S : Type*} [Field k] [Ring S] [Algebra k S]
variable {n : Type*} [Fintype n] [DecidableEq n] {m : Type*} [Fintype m] [DecidableEq m]

/-- `M ↦ Σ M i j • u i j`. -/
noncomputable def lin (u : n → n → S) : Matrix n n k →ₗ[k] S :=
  (Matrix.stdBasis k n n).constr k fun p => u p.1 p.2

theorem lin_single (u : n → n → S) (i j : n) : lin (k := k) u (Matrix.single i j 1) = u i j := by
  rw [← Matrix.stdBasis_eq_single, lin, Module.Basis.constr_basis]

/-- Matrix-unit relations. -/
def IsSys (u : n → n → S) : Prop := ∀ i j j' l, u i j * u j' l = if j = j' then u i l else 0

theorem lin_mul {u : n → n → S} (hu : IsSys u) (M M' : Matrix n n k) :
    lin u (M * M') = lin u M * lin u M' := by
  have : (LinearMap.mul k (Matrix n n k)).compr₂ (lin u) =
      (LinearMap.mul k S).compl₁₂ (lin u) (lin u) := by
    refine LinearMap.ext_basis (Matrix.stdBasis k n n) (Matrix.stdBasis k n n) fun p q => ?_
    obtain ⟨i, j⟩ := p
    obtain ⟨j', l⟩ := q
    simp only [Matrix.stdBasis_eq_single, LinearMap.compr₂_apply,
      LinearMap.mul_apply', LinearMap.compl₁₂_apply, lin_single]
    by_cases h : j = j'
    · subst h; rw [hu]; simp [lin_single (k := k)]
    · rw [hu]; simp [h]
  exact LinearMap.congr_fun (LinearMap.congr_fun this M) M'

omit [DecidableEq n] [DecidableEq m] in
theorem lin_mul_cross {u : n → n → S} {v : m → m → S} (h : ∀ i j i' l, u i j * v i' l = 0)
    (M : Matrix n n k) (M' : Matrix m m k) : lin u M * lin v M' = 0 := by
  classical
  have : (LinearMap.mul k S).compl₁₂ (lin u) (lin v) = 0 := by
    refine LinearMap.ext_basis (Matrix.stdBasis k n n) (Matrix.stdBasis k m m) fun p q => ?_
    obtain ⟨i, j⟩ := p
    obtain ⟨i', l⟩ := q
    simp [Matrix.stdBasis_eq_single, lin_single (k := k), h]
  exact LinearMap.congr_fun (LinearMap.congr_fun this M) M'

theorem lin_one (u : n → n → S) : lin u (1 : Matrix n n k) = ∑ i, u i i := by
  rw [← Matrix.sum_single_one (m := n) (α := k), map_sum]
  simp [lin_single]

/-- A matrix-unit relation system summing to `1` is a TauCeti complete system of matrix units. -/
theorem IsSys.toIsMatrixUnits {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) :
    TauCeti.IsMatrixUnits u :=
  ⟨hu, h1⟩

/-- The algebra map `Mₙ(k) → S` of a unital system of matrix units, as TauCeti's matrix-algebra
lift. -/
noncomputable def algHom {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) :
    Matrix n n k →ₐ[k] S :=
  (hu.toIsMatrixUnits h1).liftAlgHom k

theorem algHom_eq_tc {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) :
    algHom (k := k) hu h1 =
      (⟨hu, h1⟩ : TauCeti.IsMatrixUnits u).liftAlgHom k := rfl

theorem algHom_single {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) (i j : n) :
    algHom hu h1 (Matrix.single i j (1 : k)) = u i j := by
  rw [algHom, TauCeti.IsMatrixUnits.liftAlgHom_single, one_smul]

/-- The algebra map `Mₙ(k) × Mₘ(k) → S` of two orthogonal systems summing to `1`. -/
noncomputable def algHomProd {u : n → n → S} {v : m → m → S} (hu : IsSys u) (hv : IsSys v)
    (huv : ∀ i j i' l, u i j * v i' l = 0) (hvu : ∀ i j i' l, v i j * u i' l = 0)
    (h1 : ∑ i, u i i + ∑ i, v i i = 1) : Matrix n n k × Matrix m m k →ₐ[k] S :=
  AlgHom.ofLinearMap ((lin u).coprod (lin v)) (by simp [lin_one, h1]) fun x y => by
    obtain ⟨P, Q⟩ := x
    obtain ⟨P', Q'⟩ := y
    simp only [Prod.mk_mul_mk, LinearMap.coprod_apply, lin_mul hu, lin_mul hv, add_mul, mul_add,
      lin_mul_cross huv, lin_mul_cross hvu, add_zero, zero_add]

theorem algHomProd_fst {u : n → n → S} {v : m → m → S} (hu : IsSys u) (hv : IsSys v)
    (huv : ∀ i j i' l, u i j * v i' l = 0) (hvu : ∀ i j i' l, v i j * u i' l = 0)
    (h1 : ∑ i, u i i + ∑ i, v i i = 1) (i j : n) :
    algHomProd (k := k) hu hv huv hvu h1 (Matrix.single i j 1, 0) = u i j := by
  simp [algHomProd, lin_single (k := k)]

theorem algHomProd_snd {u : n → n → S} {v : m → m → S} (hu : IsSys u) (hv : IsSys v)
    (huv : ∀ i j i' l, u i j * v i' l = 0) (hvu : ∀ i j i' l, v i j * u i' l = 0)
    (h1 : ∑ i, u i i + ∑ i, v i i = 1) (i j : m) :
    algHomProd (k := k) hu hv huv hvu h1 (0, Matrix.single i j 1) = v i j := by
  simp [algHomProd, lin_single (k := k)]

/-- Two algebra maps out of `Mₙ(k)` agreeing on the matrix units agree. -/
theorem algHom_ext {f g : Matrix n n k →ₐ[k] S}
    (h : ∀ i j, f (Matrix.single i j 1) = g (Matrix.single i j 1)) : f = g := by
  have : f.toLinearMap = g.toLinearMap :=
    (Matrix.stdBasis k n n).ext fun p => by
      obtain ⟨i, j⟩ := p; simpa [Matrix.stdBasis_eq_single] using h i j
  exact AlgHom.toLinearMap_injective this

/-- Two algebra maps out of `Mₙ(k) × Mₘ(k)` agreeing on the matrix units agree. -/
theorem algHom_ext_prod {f g : Matrix n n k × Matrix m m k →ₐ[k] S}
    (h₁ : ∀ i j, f (Matrix.single i j 1, 0) = g (Matrix.single i j 1, 0))
    (h₂ : ∀ i j, f (0, Matrix.single i j 1) = g (0, Matrix.single i j 1)) : f = g := by
  have e₁ : f.toLinearMap ∘ₗ LinearMap.inl k _ _ = g.toLinearMap ∘ₗ LinearMap.inl k _ _ :=
    (Matrix.stdBasis k n n).ext fun p => by
      obtain ⟨i, j⟩ := p; simpa [Matrix.stdBasis_eq_single] using h₁ i j
  have e₂ : f.toLinearMap ∘ₗ LinearMap.inr k _ _ = g.toLinearMap ∘ₗ LinearMap.inr k _ _ :=
    (Matrix.stdBasis k m m).ext fun p => by
      obtain ⟨i, j⟩ := p; simpa [Matrix.stdBasis_eq_single] using h₂ i j
  exact AlgHom.toLinearMap_injective (LinearMap.prod_ext e₁ e₂)

end MatrixUnits

end DartLean
