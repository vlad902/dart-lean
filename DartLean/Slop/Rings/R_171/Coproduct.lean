module

public import DartLean.Slop.FreeAlgebra.CoproductHereditary
public import DartLean.Slop.Matrix.MatrixUnitsAlgHom
public import DartLean.Slop.Rings.R_171.CoproductSimp
public import DartLean.Slop.Rings.R_171.Def
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-! # `RING_000171` as a coproduct of semisimple algebras over `k²`

`S = R_171 = k⟨e, x₀, x₁, y₀, y₁ ∣ e² = e, yᵢxⱼ = δᵢⱼ, x₀y₀ + x₁y₁ = 1⟩` is the coproduct over
`R₀ = k² = span{a = x₀y₀, b = x₁y₁}` of

* `A₂ = M₂(k)`, matrix units `xᵢyⱼ`, and
* `A₁ = M₃(k) × M₃(k)`, matrix units `P''ᵢ e Q''ⱼ` and `P''ᵢ (1-e) Q''ⱼ` with
  `P'' = (x₀x₀, x₀x₁, x₁)`, `Q'' = (y₀y₀, y₁y₀, y₁)` (`a ↦ (E₀₀+E₁₁, E₀₀+E₁₁)`, `b ↦ (E₂₂, E₂₂)`).

Conversely, in any ring with compatible copies of `A₁` and `A₂` the elements
`X₀ = U₀₂e₁₀ + U₁₂`, `Y₀ = e₀₁U₂₀ + U₂₁`, `X₁ = e₁₀U₀₂e₁₀ + e₁₀U₁₂`, `Y₁ = e₀₁U₂₀e₀₁ + U₂₁e₀₁`,
`E = Y₁ U⁰₂₂ X₁` (`U = ` both components) satisfy the relations of `S` (`R_171.Cop.rels`).  Applied
to Bergman's module `N` this identifies `S` with the coproduct (`CoprodWords.NF.basisOfRep`), so
`S` is left hereditary (`CoprodWords.NF.projective_ideal`).
-/

namespace DartLean

namespace R_171.Cop

open Matrix

/-! ### Computations in a ring with compatible copies of `M₃(k)²` and `M₂(k)` -/

section Z

variable {k : Type*} [Field k] {Z : Type*} [Ring Z] [Algebra k Z]
  (φ₁ : Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k →ₐ[k] Z)
  (φ₂ : Matrix (Fin 2) (Fin 2) k →ₐ[k] Z)

/-- `a ∈ A₁`. -/
def aMat : Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k :=
  (single 0 0 1 + single 1 1 1, single 0 0 1 + single 1 1 1)

/-- `b ∈ A₁`. -/
def bMat : Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k := (single 2 2 1, single 2 2 1)

/-- `U i j = φ₁ (Eᵢⱼ, Eᵢⱼ)`. -/
def U (i j : Fin 3) : Z := φ₁ (single i j 1, single i j 1)

/-- `U⁰ i j = φ₁ (Eᵢⱼ, 0)`. -/
def U0 (i j : Fin 3) : Z := φ₁ (single i j 1, 0)

/-- `e i j = φ₂ Eᵢⱼ`. -/
def e2 (i j : Fin 2) : Z := φ₂ (single i j 1)

variable {φ₁ φ₂}

theorem U_mul_U (i j j' l : Fin 3) :
    U φ₁ i j * U φ₁ j' l = if j = j' then U φ₁ i l else 0 := by
  rw [U, U, ← map_mul, Prod.mk_mul_mk]
  split_ifs with h
  · subst h; simp [U]
  · simp [h, Prod.mk_zero_zero]

theorem U_mul_U' (i j j' l : Fin 3) (r : Z) :
    U φ₁ i j * (U φ₁ j' l * r) = if j = j' then U φ₁ i l * r else 0 := by
  rw [← mul_assoc, U_mul_U]; split_ifs <;> simp

theorem e2_mul_e2 (i j j' l : Fin 2) :
    e2 φ₂ i j * e2 φ₂ j' l = if j = j' then e2 φ₂ i l else 0 := by
  rw [e2, e2, ← map_mul]
  split_ifs with h
  · subst h; simp [e2]
  · simp [h]

theorem e2_mul_e2' (i j j' l : Fin 2) (r : Z) :
    e2 φ₂ i j * (e2 φ₂ j' l * r) = if j = j' then e2 φ₂ i l * r else 0 := by
  rw [← mul_assoc, e2_mul_e2]; split_ifs <;> simp

end Z

/-- Compatibility of the two copies on `R₀ = k²`. -/
class Compat {k : Type*} [Field k] {Z : Type*} [Ring Z] [Algebra k Z]
    (φ₁ : Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k →ₐ[k] Z)
    (φ₂ : outParam (Matrix (Fin 2) (Fin 2) k →ₐ[k] Z)) : Prop where
  ha : φ₁ aMat = e2 φ₂ 0 0
  hb : φ₁ bMat = e2 φ₂ 1 1

attribute [r171cop] mul_add add_mul mul_assoc U_mul_U U_mul_U' e2_mul_e2 e2_mul_e2'

section Rels

variable {k : Type*} [Field k] {Z : Type*} [Ring Z] [Algebra k Z]
  {φ₁ : Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k →ₐ[k] Z}
  {φ₂ : Matrix (Fin 2) (Fin 2) k →ₐ[k] Z} [hc : Compat φ₁ φ₂]

@[r171cop]
theorem U22 : U φ₁ 2 2 = e2 φ₂ 1 1 := hc.hb

theorem U00_add_U11 : U φ₁ 0 0 + U φ₁ 1 1 = e2 φ₂ 0 0 := by
  rw [← hc.ha, aMat, U, U, ← map_add, Prod.mk_add_mk]

@[r171cop]
theorem U_i2_e0 (i : Fin 3) (l : Fin 2) (r : Z) : U φ₁ i 2 * (e2 φ₂ 0 l * r) = 0 := by
  have : U φ₁ i 2 = U φ₁ i 2 * U φ₁ 2 2 := by rw [U_mul_U]; simp
  rw [this, U22 (φ₂ := φ₂), mul_assoc, e2_mul_e2']; simp

@[r171cop]
theorem U_i2_e0' (i : Fin 3) (l : Fin 2) : U φ₁ i 2 * e2 φ₂ 0 l = 0 := by
  simpa using U_i2_e0 (φ₁ := φ₁) (φ₂ := φ₂) i l 1

@[r171cop]
theorem e_l0_U2j (l : Fin 2) (j : Fin 3) (r : Z) : e2 φ₂ l 0 * (U φ₁ 2 j * r) = 0 := by
  have : U φ₁ 2 j = U φ₁ 2 2 * U φ₁ 2 j := by rw [U_mul_U]; simp
  rw [this, U22 (φ₂ := φ₂), mul_assoc, e2_mul_e2']; simp

@[r171cop]
theorem e_l0_U2j' (l : Fin 2) (j : Fin 3) : e2 φ₂ l 0 * U φ₁ 2 j = 0 := by
  simpa using e_l0_U2j (φ₁ := φ₁) (φ₂ := φ₂) l j 1

theorem U_ij_e1 (i : Fin 3) (j : Fin 3) (hj : j ≠ 2) (l : Fin 2) (r : Z) :
    U φ₁ i j * (e2 φ₂ 1 l * r) = 0 := by
  have : U φ₁ i j = U φ₁ i j * (U φ₁ 0 0 + U φ₁ 1 1) := by
    rw [mul_add, U_mul_U, U_mul_U]; fin_cases j <;> simp at hj ⊢
  rw [this, U00_add_U11 (φ₂ := φ₂), mul_assoc, e2_mul_e2']; simp

theorem e_l1_Uij (l : Fin 2) (i j : Fin 3) (hi : i ≠ 2) (r : Z) :
    e2 φ₂ l 1 * (U φ₁ i j * r) = 0 := by
  have : U φ₁ i j = (U φ₁ 0 0 + U φ₁ 1 1) * U φ₁ i j := by
    rw [add_mul, U_mul_U, U_mul_U]; fin_cases i <;> simp at hi ⊢
  rw [this, U00_add_U11 (φ₂ := φ₂), mul_assoc, e2_mul_e2']; simp

@[r171cop] theorem U_0j_e1 (i : Fin 3) (l : Fin 2) (r : Z) : U φ₁ i 0 * (e2 φ₂ 1 l * r) = 0 :=
  U_ij_e1 i 0 (by decide) l r
@[r171cop] theorem U_1j_e1 (i : Fin 3) (l : Fin 2) (r : Z) : U φ₁ i 1 * (e2 φ₂ 1 l * r) = 0 :=
  U_ij_e1 i 1 (by decide) l r
@[r171cop] theorem U_0j_e1' (i : Fin 3) (l : Fin 2) : U φ₁ i 0 * e2 φ₂ 1 l = 0 := by
  simpa using U_ij_e1 (φ₁ := φ₁) (φ₂ := φ₂) i 0 (by decide) l 1
@[r171cop] theorem U_1j_e1' (i : Fin 3) (l : Fin 2) : U φ₁ i 1 * e2 φ₂ 1 l = 0 := by
  simpa using U_ij_e1 (φ₁ := φ₁) (φ₂ := φ₂) i 1 (by decide) l 1
@[r171cop] theorem e_l1_U0j (l : Fin 2) (j : Fin 3) (r : Z) : e2 φ₂ l 1 * (U φ₁ 0 j * r) = 0 :=
  e_l1_Uij l 0 j (by decide) r
@[r171cop] theorem e_l1_U1j (l : Fin 2) (j : Fin 3) (r : Z) : e2 φ₂ l 1 * (U φ₁ 1 j * r) = 0 :=
  e_l1_Uij l 1 j (by decide) r
@[r171cop] theorem e_l1_U0j' (l : Fin 2) (j : Fin 3) : e2 φ₂ l 1 * U φ₁ 0 j = 0 := by
  simpa using e_l1_Uij (φ₁ := φ₁) (φ₂ := φ₂) l 0 j (by decide) 1
@[r171cop] theorem e_l1_U1j' (l : Fin 2) (j : Fin 3) : e2 φ₂ l 1 * U φ₁ 1 j = 0 := by
  simpa using e_l1_Uij (φ₁ := φ₁) (φ₂ := φ₂) l 1 j (by decide) 1

@[r171cop]
theorem e11_U2j (j : Fin 3) (r : Z) : e2 φ₂ 1 1 * (U φ₁ 2 j * r) = U φ₁ 2 j * r := by
  rw [← U22 (φ₁ := φ₁), U_mul_U']; simp
@[r171cop]
theorem e11_U2j' (j : Fin 3) : e2 φ₂ 1 1 * U φ₁ 2 j = U φ₁ 2 j := by
  simpa using e11_U2j (φ₁ := φ₁) (φ₂ := φ₂) j 1
@[r171cop]
theorem Ui2_e11 (i : Fin 3) (r : Z) : U φ₁ i 2 * (e2 φ₂ 1 1 * r) = U φ₁ i 2 * r := by
  rw [← U22 (φ₁ := φ₁), U_mul_U']; simp
@[r171cop]
theorem Ui2_e11' (i : Fin 3) : U φ₁ i 2 * e2 φ₂ 1 1 = U φ₁ i 2 := by
  simpa using Ui2_e11 (φ₁ := φ₁) (φ₂ := φ₂) i 1

theorem e00_Uij (i j : Fin 3) (hi : i ≠ 2) (r : Z) : e2 φ₂ 0 0 * (U φ₁ i j * r) = U φ₁ i j * r := by
  rw [← U00_add_U11 (φ₁ := φ₁), add_mul, U_mul_U', U_mul_U']
  fin_cases i <;> simp at hi ⊢
theorem Uij_e00 (i j : Fin 3) (hj : j ≠ 2) (r : Z) : U φ₁ i j * (e2 φ₂ 0 0 * r) = U φ₁ i j * r := by
  rw [← U00_add_U11 (φ₁ := φ₁), add_mul, mul_add, U_mul_U', U_mul_U']
  fin_cases j <;> simp at hj ⊢

@[r171cop] theorem e00_U0j (j : Fin 3) (r : Z) : e2 φ₂ 0 0 * (U φ₁ 0 j * r) = U φ₁ 0 j * r :=
  e00_Uij 0 j (by decide) r
@[r171cop] theorem e00_U1j (j : Fin 3) (r : Z) : e2 φ₂ 0 0 * (U φ₁ 1 j * r) = U φ₁ 1 j * r :=
  e00_Uij 1 j (by decide) r
@[r171cop] theorem e00_U0j' (j : Fin 3) : e2 φ₂ 0 0 * U φ₁ 0 j = U φ₁ 0 j := by
  simpa using e00_Uij (φ₁ := φ₁) (φ₂ := φ₂) 0 j (by decide) 1
@[r171cop] theorem e00_U1j' (j : Fin 3) : e2 φ₂ 0 0 * U φ₁ 1 j = U φ₁ 1 j := by
  simpa using e00_Uij (φ₁ := φ₁) (φ₂ := φ₂) 1 j (by decide) 1
@[r171cop] theorem Ui0_e00 (i : Fin 3) (r : Z) : U φ₁ i 0 * (e2 φ₂ 0 0 * r) = U φ₁ i 0 * r :=
  Uij_e00 i 0 (by decide) r
@[r171cop] theorem Ui1_e00 (i : Fin 3) (r : Z) : U φ₁ i 1 * (e2 φ₂ 0 0 * r) = U φ₁ i 1 * r :=
  Uij_e00 i 1 (by decide) r
@[r171cop] theorem Ui0_e00' (i : Fin 3) : U φ₁ i 0 * e2 φ₂ 0 0 = U φ₁ i 0 := by
  simpa using Uij_e00 (φ₁ := φ₁) (φ₂ := φ₂) i 0 (by decide) 1
@[r171cop] theorem Ui1_e00' (i : Fin 3) : U φ₁ i 1 * e2 φ₂ 0 0 = U φ₁ i 1 := by
  simpa using Uij_e00 (φ₁ := φ₁) (φ₂ := φ₂) i 1 (by decide) 1

attribute [r171cop] U00_add_U11
@[r171cop] theorem U00_add_U11_mul (r : Z) : U φ₁ 0 0 * r + U φ₁ 1 1 * r = e2 φ₂ 0 0 * r := by
  rw [← add_mul, U00_add_U11 (φ₂ := φ₂)]
@[r171cop] theorem mul_U00_add_U11 (r : Z) : r * U φ₁ 0 0 + r * U φ₁ 1 1 = r * e2 φ₂ 0 0 := by
  rw [← mul_add, U00_add_U11 (φ₂ := φ₂)]
@[r171cop] theorem mul_U00_add_U11_mul (r s : Z) :
    r * (U φ₁ 0 0 * s) + r * (U φ₁ 1 1 * s) = r * (e2 φ₂ 0 0 * s) := by
  rw [← mul_add, ← add_mul, U00_add_U11 (φ₂ := φ₂)]

@[r171cop]
theorem e2_sum : e2 φ₂ 0 0 + e2 φ₂ 1 1 = 1 := by
  rw [e2, e2, ← map_add, ← map_one φ₂]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

variable (φ₁ φ₂)

/-- The image of `x₀`. -/
def X0 : Z := U φ₁ 0 2 * e2 φ₂ 1 0 + U φ₁ 1 2
/-- The image of `y₀`. -/
def Y0 : Z := e2 φ₂ 0 1 * U φ₁ 2 0 + U φ₁ 2 1
/-- The image of `x₁`. -/
def X1 : Z := e2 φ₂ 1 0 * (U φ₁ 0 2 * e2 φ₂ 1 0) + e2 φ₂ 1 0 * U φ₁ 1 2
/-- The image of `y₁`. -/
def Y1 : Z := e2 φ₂ 0 1 * (U φ₁ 2 0 * e2 φ₂ 0 1) + U φ₁ 2 1 * e2 φ₂ 0 1

attribute [r171cop] X0 Y0 X1 Y1

variable {φ₁ φ₂}

theorem Y0_X0 : Y0 φ₁ φ₂ * X0 φ₁ φ₂ = 1 := by simp [r171cop]
theorem Y0_X1 : Y0 φ₁ φ₂ * X1 φ₁ φ₂ = 0 := by simp [r171cop]
theorem Y1_X0 : Y1 φ₁ φ₂ * X0 φ₁ φ₂ = 0 := by simp [r171cop]
theorem Y1_X1 : Y1 φ₁ φ₂ * X1 φ₁ φ₂ = 1 := by simp [r171cop]
theorem X0_Y0 : X0 φ₁ φ₂ * Y0 φ₁ φ₂ = e2 φ₂ 0 0 := by simp [r171cop]
theorem X0_Y1 : X0 φ₁ φ₂ * Y1 φ₁ φ₂ = e2 φ₂ 0 1 := by simp [r171cop]
theorem X1_Y0 : X1 φ₁ φ₂ * Y0 φ₁ φ₂ = e2 φ₂ 1 0 := by simp [r171cop]
theorem X1_Y1 : X1 φ₁ φ₂ * Y1 φ₁ φ₂ = e2 φ₂ 1 1 := by simp [r171cop]

variable (φ₁ φ₂) in
/-- `P''ᵢ`. -/
def PP (i : Fin 3) : Z := ![X0 φ₁ φ₂ * X0 φ₁ φ₂, X0 φ₁ φ₂ * X1 φ₁ φ₂, X1 φ₁ φ₂] i
variable (φ₁ φ₂) in
/-- `Q''ⱼ`. -/
def QQ (j : Fin 3) : Z := ![Y0 φ₁ φ₂ * Y0 φ₁ φ₂, Y1 φ₁ φ₂ * Y0 φ₁ φ₂, Y1 φ₁ φ₂] j

theorem X0_Y0' (r : Z) : X0 φ₁ φ₂ * (Y0 φ₁ φ₂ * r) = e2 φ₂ 0 0 * r := by
  rw [← mul_assoc, X0_Y0]
theorem X0_Y1' (r : Z) : X0 φ₁ φ₂ * (Y1 φ₁ φ₂ * r) = e2 φ₂ 0 1 * r := by
  rw [← mul_assoc, X0_Y1]
theorem X1_Y0' (r : Z) : X1 φ₁ φ₂ * (Y0 φ₁ φ₂ * r) = e2 φ₂ 1 0 * r := by
  rw [← mul_assoc, X1_Y0]
theorem X1_Y1' (r : Z) : X1 φ₁ φ₂ * (Y1 φ₁ φ₂ * r) = e2 φ₂ 1 1 * r := by
  rw [← mul_assoc, X1_Y1]

theorem PP_QQ (i j : Fin 3) : PP φ₁ φ₂ i * QQ φ₁ φ₂ j = U φ₁ i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [PP, QQ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_assoc,
      X0_Y0', X0_Y1', X1_Y0', X1_Y1', X0_Y1, X1_Y1] <;>
    simp [r171cop]

variable (φ₁ φ₂) in
/-- The image of `e`. -/
def Eo : Z := Y1 φ₁ φ₂ * (U0 φ₁ 2 2 * X1 φ₁ φ₂)

omit hc in
theorem U_mul_U0 (i j j' l : Fin 3) :
    U φ₁ i j * U0 φ₁ j' l = if j = j' then U0 φ₁ i l else 0 := by
  rw [U, U0, ← map_mul, Prod.mk_mul_mk]
  split_ifs with h
  · subst h; simp [U0]
  · simp [h, Prod.mk_zero_zero]

omit hc in
theorem U0_mul_U (i j j' l : Fin 3) :
    U0 φ₁ i j * U φ₁ j' l = if j = j' then U0 φ₁ i l else 0 := by
  rw [U, U0, ← map_mul, Prod.mk_mul_mk]
  split_ifs with h
  · subst h; simp [U0]
  · simp [h, Prod.mk_zero_zero]

omit hc in
theorem U0_mul_U0 (i j j' l : Fin 3) :
    U0 φ₁ i j * U0 φ₁ j' l = if j = j' then U0 φ₁ i l else 0 := by
  rw [U0, U0, ← map_mul, Prod.mk_mul_mk]
  split_ifs with h
  · subst h; simp [U0]
  · simp [h, Prod.mk_zero_zero]

theorem Eo_mul_Eo : Eo φ₁ φ₂ * Eo φ₁ φ₂ = Eo φ₁ φ₂ := by
  simp only [Eo, mul_assoc]
  rw [X1_Y1', ← U22 (φ₁ := φ₁), ← mul_assoc (U0 φ₁ 2 2), U0_mul_U]
  simp only [↓reduceIte]
  rw [← mul_assoc (U0 φ₁ 2 2), U0_mul_U0]
  simp only [↓reduceIte]

theorem PP_Eo_QQ (i j : Fin 3) : PP φ₁ φ₂ i * Eo φ₁ φ₂ * QQ φ₁ φ₂ j = U0 φ₁ i j := by
  have h1 : PP φ₁ φ₂ i * Y1 φ₁ φ₂ = U φ₁ i 2 := PP_QQ i 2
  have h2 : X1 φ₁ φ₂ * QQ φ₁ φ₂ j = U φ₁ 2 j := PP_QQ 2 j
  rw [Eo, ← mul_assoc, ← mul_assoc, h1, mul_assoc, mul_assoc, h2, U0_mul_U]
  simp only [↓reduceIte]
  rw [U_mul_U0]
  simp only [↓reduceIte]

theorem PP_one_sub_Eo_QQ (i j : Fin 3) :
    PP φ₁ φ₂ i * (1 - Eo φ₁ φ₂) * QQ φ₁ φ₂ j = φ₁ (0, Matrix.single i j 1) := by
  rw [mul_sub, sub_mul, mul_one, PP_QQ, PP_Eo_QQ, U, U0, ← map_sub, Prod.mk_sub_mk, sub_self,
    sub_zero]

end Rels


/-! ### The alphabet, the factors and their homogeneous bases -/

/-- `A₁`-letters `(c, i, j)` (matrix unit `Eᵢⱼ` in component `c`), except `(1,1,1)`, `(1,2,2)`. -/
abbrev L1 : Type := {t : Fin 2 × Fin 3 × Fin 3 // ¬ (t.1 = 1 ∧ t.2.1 = t.2.2 ∧ t.2.1 ≠ 0)}

/-- All letters: `A₁`-letters and the `A₂`-letters `e₀₁` (`inr 0`), `e₁₀` (`inr 1`). -/
abbrev Let : Type := L1 ⊕ Fin 2

/-- Index of a row of `M₃`: rows `0, 1` belong to `a`, row `2` to `b`. -/
def idx (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

/-- The other index of `Fin 2`. -/
def flip2 (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

/-- The alphabet (`false` = `A₁ = M₃(k)²`, `true` = `A₂ = M₂(k)`). -/
def alph : CoprodWords.Alph (Fin 2) Bool Let where
  fac := Sum.elim (fun _ => false) (fun _ => true)
  src := Sum.elim (fun t => idx t.val.2.1) (fun b => b)
  tgt := Sum.elim (fun t => idx t.val.2.2) flip2

variable (k : Type*) [Field k]

/-- The factors. -/
abbrev A : Bool → Type _
  | false => Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k
  | true => Matrix (Fin 2) (Fin 2) k

instance instRingA : ∀ l, Ring (A k l)
  | false => inferInstanceAs (Ring (Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k))
  | true => inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) k))

instance instAlgebraA : ∀ l, Algebra k (A k l)
  | false => inferInstanceAs (Algebra k (Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k))
  | true => inferInstanceAs (Algebra k (Matrix (Fin 2) (Fin 2) k))

/-- The matrix unit `(Eᵢⱼ, 0)` or `(0, Eᵢⱼ)`. -/
def unit1 (t : Fin 2 × Fin 3 × Fin 3) : Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k :=
  if t.1 = 0 then (single t.2.1 t.2.2 1, 0) else (0, single t.2.1 t.2.2 1)

/-- The intended basis vectors. -/
def vec : (l : Bool) → CoprodWords.NF.BIdx alph l → A k l
  | false, .inl 0 => aMat
  | false, .inl 1 => bMat
  | false, .inr ⟨.inl t, _⟩ => unit1 k t.val
  | false, .inr ⟨.inr _, _⟩ => 0
  | true, .inl i => single i i 1
  | true, .inr ⟨.inr b, _⟩ => single b (flip2 b) 1
  | true, .inr ⟨.inl _, _⟩ => 0


theorem card_BIdx_false : Fintype.card (CoprodWords.NF.BIdx alph false) = 18 := by
  rfl

theorem card_BIdx_true : Fintype.card (CoprodWords.NF.BIdx alph true) = 4 := by
  rfl


theorem mem_span_of_singles {n : Type*} [Finite n] [DecidableEq n] {V : Submodule k (Matrix n n k)}
    (h : ∀ i j, single i j (1 : k) ∈ V) (M : Matrix n n k) : M ∈ V := by
  have := Fintype.ofFinite n
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have : single i j (M i j) = M i j • single i j (1 : k) := by simp [Matrix.smul_single]
  rw [this]; exact Submodule.smul_mem _ _ (h i j)

theorem span_vec_true : ⊤ ≤ Submodule.span k (Set.range (vec k true)) := by
  intro M _
  refine mem_span_of_singles k (fun i j => ?_) M
  by_cases hij : i = j
  · subst hij; exact Submodule.subset_span ⟨.inl i, rfl⟩
  · refine Submodule.subset_span ⟨.inr ⟨.inr i, rfl⟩, ?_⟩
    have : flip2 i = j := by fin_cases i <;> fin_cases j <;> simp_all [flip2]
    simp [vec, this]

theorem span_vec_false : ⊤ ≤ Submodule.span k (Set.range (vec k false)) := by
  set V := Submodule.span k (Set.range (vec k false))
  have hlet : ∀ t : Fin 2 × Fin 3 × Fin 3, ¬ (t.1 = 1 ∧ t.2.1 = t.2.2 ∧ t.2.1 ≠ 0) →
      unit1 k t ∈ V := fun t ht => Submodule.subset_span ⟨.inr ⟨.inl ⟨t, ht⟩, rfl⟩, rfl⟩
  have ha : aMat ∈ V := Submodule.subset_span ⟨.inl 0, rfl⟩
  have hb : bMat ∈ V := Submodule.subset_span ⟨.inl 1, rfl⟩
  have h0 : ∀ i j : Fin 3, ((single i j (1 : k)), (0 : Matrix (Fin 3) (Fin 3) k)) ∈ V := by
    intro i j
    have := hlet (0, i, j) (by simp)
    simpa [unit1] using this
  have h1 : ∀ i j : Fin 3, ((0 : Matrix (Fin 3) (Fin 3) k), single i j (1 : k)) ∈ V := by
    intro i j
    by_cases hij : i = j ∧ i ≠ 0
    · obtain ⟨rfl, hi⟩ := hij
      fin_cases i
      · exact absurd rfl hi
      · have e : ((0 : Matrix (Fin 3) (Fin 3) k), single 1 1 (1 : k)) =
            aMat - (single 0 0 1, 0) - (single 1 1 1, 0) - unit1 k (1, 0, 0) := by
          simp [aMat, unit1]
        change ((0 : Matrix (Fin 3) (Fin 3) k), single 1 1 (1 : k)) ∈ V
        rw [e]
        exact sub_mem (sub_mem (sub_mem ha (h0 0 0)) (h0 1 1)) (hlet _ (by simp))
      · have e : ((0 : Matrix (Fin 3) (Fin 3) k), single 2 2 (1 : k)) =
            bMat - (single 2 2 1, 0) := by
          simp [bMat]
        change ((0 : Matrix (Fin 3) (Fin 3) k), single 2 2 (1 : k)) ∈ V
        rw [e]
        exact sub_mem hb (h0 2 2)
    · have := hlet (1, i, j) (by simpa using hij)
      simpa [unit1] using this
  rintro ⟨P, Q⟩ _
  have hP : (P, (0 : Matrix (Fin 3) (Fin 3) k)) ∈ V := by
    have : (Submodule.comap (LinearMap.inl k _ (Matrix (Fin 3) (Fin 3) k)) V) = ⊤ :=
      eq_top_iff.2 fun M _ => mem_span_of_singles k (V := Submodule.comap
        (LinearMap.inl k _ (Matrix (Fin 3) (Fin 3) k)) V) (fun i j => h0 i j) M
    have hm : P ∈ Submodule.comap (LinearMap.inl k _ (Matrix (Fin 3) (Fin 3) k)) V := by
      rw [this]; trivial
    exact hm
  have hQ : ((0 : Matrix (Fin 3) (Fin 3) k), Q) ∈ V := by
    have hm : Q ∈ Submodule.comap (LinearMap.inr k (Matrix (Fin 3) (Fin 3) k) _) V :=
      mem_span_of_singles k (V := Submodule.comap
        (LinearMap.inr k (Matrix (Fin 3) (Fin 3) k) _) V) (fun i j => h1 i j) Q
    exact hm
  have : (P, Q) = (P, 0) + (0, Q) := by simp
  rw [this]; exact add_mem hP hQ


theorem span_vec (l : Bool) : ⊤ ≤ Submodule.span k (Set.range (vec k l)) := by
  cases l
  · exact span_vec_false k
  · exact span_vec_true k

theorem card_eq_finrank (l : Bool) :
    Fintype.card (CoprodWords.NF.BIdx alph l) = Module.finrank k (A k l) := by
  cases l
  · rw [card_BIdx_false]
    change 18 = Module.finrank k (Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k)
    simp [Module.finrank_prod, Module.finrank_matrix]
  · rw [card_BIdx_true]
    change 4 = Module.finrank k (Matrix (Fin 2) (Fin 2) k)
    simp [Module.finrank_matrix]

/-- The homogeneous basis of a factor. -/
noncomputable def B (l : Bool) : Module.Basis (CoprodWords.NF.BIdx alph l) k (A k l) :=
  Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank (span_vec k l)
    (card_eq_finrank k l)) (span_vec k l)

theorem B_apply (l : Bool) (τ : CoprodWords.NF.BIdx alph l) : B k l τ = vec k l τ :=
  Module.Basis.mk_apply _ _ _

theorem inl_mul_true (i : Fin 2) (τ : CoprodWords.NF.BIdx alph true) :
    vec k true (.inl i) * vec k true τ =
      if i = CoprodWords.NF.lIdx τ then vec k true τ else 0 := by
  rcases τ with j | ⟨x | b, hx⟩
  · fin_cases i <;> fin_cases j <;> simp [vec]
  · exact absurd hx (by simp [alph])
  · fin_cases i <;> fin_cases b <;> simp [vec, alph, flip2, CoprodWords.NF.lIdx]


theorem mul_inl_true (j : Fin 2) (τ : CoprodWords.NF.BIdx alph true) :
    vec k true τ * vec k true (.inl j) =
      if j = CoprodWords.NF.rIdx τ then vec k true τ else 0 := by
  rcases τ with i | ⟨x | b, hx⟩
  · fin_cases i <;> fin_cases j <;> simp [vec]
  · exact absurd hx (by simp [alph])
  · fin_cases j <;> fin_cases b <;> simp [vec, alph, flip2, CoprodWords.NF.rIdx]

theorem inl_mul_false (i : Fin 2) (τ : CoprodWords.NF.BIdx alph false) :
    vec k false (.inl i) * vec k false τ =
      if i = CoprodWords.NF.lIdx τ then vec k false τ else 0 := by
  rcases τ with j | ⟨⟨⟨c, a, b⟩, ht⟩ | x, hx⟩
  · fin_cases i <;> fin_cases j <;> simp [vec, aMat, bMat, add_mul, mul_add]
  · fin_cases i <;> fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp_all [vec, aMat, bMat, unit1, alph, idx, CoprodWords.NF.lIdx, add_mul]
  · exact absurd hx (by simp [alph])

theorem mul_inl_false (j : Fin 2) (τ : CoprodWords.NF.BIdx alph false) :
    vec k false τ * vec k false (.inl j) =
      if j = CoprodWords.NF.rIdx τ then vec k false τ else 0 := by
  rcases τ with i | ⟨⟨⟨c, a, b⟩, ht⟩ | x, hx⟩
  · fin_cases i <;> fin_cases j <;> simp [vec, aMat, bMat, add_mul, mul_add]
  · fin_cases j <;> fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp_all [vec, aMat, bMat, unit1, alph, idx, CoprodWords.NF.rIdx, mul_add]
  · exact absurd hx (by simp [alph])


/-! ### The homogeneous bases -/

/-- The homogeneous bases of `A₁`, `A₂`. -/
noncomputable def H : CoprodWords.NF.HomBasis alph k (A k) where
  B := B k
  inl_mul l i τ := by
    simp only [B_apply]
    cases l
    · exact inl_mul_false k i τ
    · exact inl_mul_true k i τ
  mul_inl l j τ := by
    simp only [B_apply]
    cases l
    · exact mul_inl_false k j τ
    · exact mul_inl_true k j τ
  sum_inl l := by
    rw [Fin.sum_univ_two, B_apply, B_apply]
    cases l
    · change aMat + bMat = (1 : Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k)
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [aMat, bMat]
    · change single 0 0 1 + single 1 1 1 = (1 : Matrix (Fin 2) (Fin 2) k)
      ext i j; fin_cases i <;> fin_cases j <;> simp

instance isSemisimpleRing_A (l : Bool) : IsSemisimpleRing (A k l) := by
  cases l
  · exact inferInstanceAs (IsSemisimpleRing (Matrix (Fin 3) (Fin 3) k × Matrix (Fin 3) (Fin 3) k))
  · exact inferInstanceAs (IsSemisimpleRing (Matrix (Fin 2) (Fin 2) k))


/-! ### The algebra maps `β : A_l → R_171` -/

section SideS

universe u

variable (prm : R_171.Param.{u})

local notation "K" => R_171.K prm
local notation "RS" => R_171 prm
local notation "xx" => R_171.x prm
local notation "yy" => R_171.y prm
local notation "ee" => R_171.e prm

theorem yx (i j : Fin 2) (r : RS) : yy i * (xx j * r) = if i = j then r else 0 := by
  rw [← mul_assoc, R_171.y_mul_x]; split_ifs <;> simp

/-- `P''`. -/
noncomputable def PS (i : Fin 3) : RS := ![xx 0 * xx 0, xx 0 * xx 1, xx 1] i
/-- `Q''`. -/
noncomputable def QS (j : Fin 3) : RS := ![yy 0 * yy 0, yy 1 * yy 0, yy 1] j

theorem QS_PS (i j : Fin 3) : QS prm i * PS prm j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [PS, QS, mul_assoc, yx, R_171.y_mul_x]

theorem QS_PS' (i j : Fin 3) (r : RS) : QS prm i * (PS prm j * r) = if i = j then r else 0 := by
  rw [← mul_assoc, QS_PS]; split_ifs <;> simp

theorem sum_PS_QS : ∑ i, PS prm i * QS prm i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [PS, QS, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h := R_171.x_mul_y_add prm
  have e : xx 0 * xx 0 * (yy 0 * yy 0) + xx 0 * xx 1 * (yy 1 * yy 0) =
      xx 0 * (xx 0 * yy 0 + xx 1 * yy 1) * yy 0 := by
    simp only [mul_add, add_mul, mul_assoc]
  rw [e, h, mul_one, h]

/-- The matrix units of the first copy of `M₃`. -/
noncomputable def uS (i j : Fin 3) : RS := PS prm i * (ee * QS prm j)
/-- The matrix units of the second copy of `M₃`. -/
noncomputable def vS (i j : Fin 3) : RS := PS prm i * ((1 - ee) * QS prm j)

theorem isSys_u : MatrixUnits.IsSys (uS prm) := by
  intro i j j' l
  simp only [uS, mul_assoc, QS_PS']
  split_ifs <;> simp [← mul_assoc, R_171.e_mul_e]

theorem isSys_v : MatrixUnits.IsSys (vS prm) := by
  intro i j j' l
  simp only [vS, mul_assoc, QS_PS']
  have : (1 - ee) * (1 - ee) = 1 - ee := by
    rw [sub_mul, one_mul, mul_sub, mul_one, R_171.e_mul_e, sub_self, sub_zero]
  split_ifs <;> simp [← mul_assoc, this]

theorem uv_cross (i j i' l : Fin 3) : uS prm i j * vS prm i' l = 0 := by
  simp only [uS, vS, mul_assoc, QS_PS']
  have : ee * (1 - ee) = 0 := by rw [mul_sub, mul_one, R_171.e_mul_e, sub_self]
  split_ifs <;> simp [← mul_assoc, this]

theorem vu_cross (i j i' l : Fin 3) : vS prm i j * uS prm i' l = 0 := by
  simp only [uS, vS, mul_assoc, QS_PS']
  have : (1 - ee) * ee = 0 := by rw [sub_mul, one_mul, R_171.e_mul_e, sub_self]
  split_ifs <;> simp [← mul_assoc, this]

theorem uv_sum : ∑ i, uS prm i i + ∑ i, vS prm i i = 1 := by
  rw [← Finset.sum_add_distrib, ← sum_PS_QS prm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [uS, vS, ← mul_add, ← add_mul, add_sub_cancel, one_mul]

theorem isSys_xy : MatrixUnits.IsSys fun i j : Fin 2 => xx i * yy j := by
  intro i j j' l
  rw [mul_assoc, yx]; split_ifs <;> simp

theorem xy_sum : ∑ i : Fin 2, xx i * yy i = 1 := by
  rw [Fin.sum_univ_two, R_171.x_mul_y_add]

/-- `β : A_l → R_171`. -/
noncomputable def β : (l : Bool) → A K l →ₐ[K] RS
  | false => MatrixUnits.algHomProd (isSys_u prm) (isSys_v prm) (uv_cross prm) (vu_cross prm)
      (uv_sum prm)
  | true => MatrixUnits.algHom (isSys_xy prm) (xy_sum prm)

/-- `R₀ = span{x₀y₀, x₁y₁}`. -/
noncomputable def ES (i : Fin 2) : RS := xx i * yy i

theorem uS_add_vS (i j : Fin 3) : uS prm i j + vS prm i j = PS prm i * QS prm j := by
  rw [uS, vS, ← mul_add, ← add_mul, add_sub_cancel, one_mul]

theorem β_false_apply (M N : Matrix (Fin 3) (Fin 3) K) :
    β prm false (M, N) = MatrixUnits.lin (uS prm) M + MatrixUnits.lin (vS prm) N := rfl

theorem hE (l : Bool) (i : Fin 2) : β prm l (B K l (.inl i)) = ES prm i := by
  rw [B_apply]
  cases l
  · fin_cases i
    · change β prm false aMat = _
      rw [aMat, β_false_apply, map_add, map_add, MatrixUnits.lin_single, MatrixUnits.lin_single,
        MatrixUnits.lin_single, MatrixUnits.lin_single, add_add_add_comm, uS_add_vS, uS_add_vS]
      simp only [PS, QS, ES, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h := R_171.x_mul_y_add prm
      have e : xx 0 * xx 0 * (yy 0 * yy 0) + xx 0 * xx 1 * (yy 1 * yy 0) =
          xx 0 * (xx 0 * yy 0 + xx 1 * yy 1) * yy 0 := by
        simp only [mul_add, add_mul, mul_assoc]
      rw [e, h, mul_one]
      rfl
    · change β prm false bMat = _
      rw [bMat, β_false_apply, MatrixUnits.lin_single, MatrixUnits.lin_single, uS_add_vS]
      rfl
  · fin_cases i <;> simp [β, vec, ES, MatrixUnits.algHom_single]

/-! ### The representation `γ : R_171 → End_k N` -/

/-- Bergman's module for `R_171`. -/
abbrev NN : Type u := CoprodWords.NF.N alph K

/-- `ρ_{A₁}`. -/
noncomputable abbrev rho1 : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K →ₐ[K]
    Module.End K (NN prm) := CoprodWords.NF.rho (H K) false

/-- `ρ_{A₂}`. -/
noncomputable abbrev rho2 : Matrix (Fin 2) (Fin 2) K →ₐ[K] Module.End K (NN prm) :=
  CoprodWords.NF.rho (H K) true

instance compat : @Compat K _ (Module.End K (NN prm)) _ _ (rho1 prm) (rho2 prm) where
  ha := by
    have := CoprodWords.NF.rho_inl_eq (H K) false true 0
    change rho1 prm (B K false (.inl 0)) = rho2 prm (B K true (.inl 0)) at this
    rw [B_apply, B_apply] at this
    exact this
  hb := by
    have := CoprodWords.NF.rho_inl_eq (H K) false true 1
    change rho1 prm (B K false (.inl 1)) = rho2 prm (B K true (.inl 1)) at this
    rw [B_apply, B_apply] at this
    exact this

/-- Images of the generators. -/
noncomputable def gimg : R_171.Gen → Module.End K (NN prm)
  | .e => Eo (rho1 prm) (rho2 prm)
  | .x i => ![X0 (rho1 prm) (rho2 prm), X1 (rho1 prm) (rho2 prm)] i
  | .y i => ![Y0 (rho1 prm) (rho2 prm), Y1 (rho1 prm) (rho2 prm)] i

/-- On the free algebra. -/
noncomputable def γFree : R_171.Free prm →ₐ[K] Module.End K (NN prm) :=
  FreeAlgebra.lift K (gimg prm)

theorem γFree_g (t : R_171.Gen) : γFree prm (R_171.g prm t) = gimg prm t := by
  simp [γFree, R_171.g, FreeAlgebra.lift_ι_apply]

theorem γFree_rel : ∀ ⦃a b : R_171.Free prm⦄, R_171.Rel prm a b → γFree prm a = γFree prm b := by
  rintro _ _ h
  cases h with
  | e_sq => simp only [map_mul, γFree_g, gimg]; exact Eo_mul_Eo
  | y_x_same i =>
      simp only [map_mul, map_one, γFree_g, gimg]
      fin_cases i
      · exact Y0_X0
      · exact Y1_X1
  | y_x_diff i j hij =>
      simp only [map_mul, map_zero, γFree_g, gimg]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Y0_X1
      · exact Y1_X0
      · exact absurd rfl hij
  | x_y_sum =>
      simp only [map_add, map_mul, map_one, γFree_g, gimg]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [X0_Y0, X1_Y1, e2_sum]

/-- `γ : R_171 → End_k N`. -/
noncomputable def γ : R_171 prm →ₐ[K] Module.End K (NN prm) :=
  RingQuot.liftAlgHom K ⟨γFree prm, γFree_rel prm⟩

theorem γ_mk (a : R_171.Free prm) : γ prm (R_171.mk prm a) = γFree prm a := by
  rw [γ, R_171.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem γ_e : γ prm ee = Eo (rho1 prm) (rho2 prm) := by
  rw [R_171.e, γ_mk, γFree_g]; rfl
theorem γ_x (i : Fin 2) : γ prm (xx i) = ![X0 (rho1 prm) (rho2 prm), X1 (rho1 prm) (rho2 prm)] i := by
  rw [R_171.x, γ_mk, γFree_g]; rfl
theorem γ_y (i : Fin 2) : γ prm (yy i) = ![Y0 (rho1 prm) (rho2 prm), Y1 (rho1 prm) (rho2 prm)] i := by
  rw [R_171.y, γ_mk, γFree_g]; rfl

theorem γ_PS (i : Fin 3) : γ prm (PS prm i) = PP (rho1 prm) (rho2 prm) i := by
  fin_cases i <;> simp [PS, PP, γ_x]
theorem γ_QS (j : Fin 3) : γ prm (QS prm j) = QQ (rho1 prm) (rho2 prm) j := by
  fin_cases j <;> simp [QS, QQ, γ_y]

theorem hγ (l : Bool) (a : A K l) : γ prm (β prm l a) = CoprodWords.NF.rho (H K) l a := by
  cases l
  · have : ((γ prm).comp (β prm false) : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K
        →ₐ[K] _) = rho1 prm := by
      refine MatrixUnits.algHom_ext_prod (k := K) (S := Module.End K (NN prm)) (n := Fin 3)
        (m := Fin 3) (f := (γ prm).comp (β prm false)) (g := rho1 prm) (fun i j => ?_) (fun i j => ?_)
      · rw [AlgHom.comp_apply, β, MatrixUnits.algHomProd_fst, uS, map_mul, map_mul, γ_PS, γ_e,
          γ_QS, ← mul_assoc, PP_Eo_QQ]
        rfl
      · rw [AlgHom.comp_apply, β, MatrixUnits.algHomProd_snd, vS, map_mul, map_mul, map_sub,
          map_one, γ_PS, γ_e, γ_QS, ← mul_assoc, PP_one_sub_Eo_QQ]
    exact DFunLike.congr_fun this a
  · have : ((γ prm).comp (β prm true) : Matrix (Fin 2) (Fin 2) K →ₐ[K] _) = rho2 prm := by
      refine MatrixUnits.algHom_ext (k := K) (S := Module.End K (NN prm)) (n := Fin 2)
        (f := (γ prm).comp (β prm true)) (g := rho2 prm) fun i j => ?_
      rw [AlgHom.comp_apply, β, MatrixUnits.algHom_single, map_mul, γ_x, γ_y]
      fin_cases i <;> fin_cases j
      · exact X0_Y0
      · exact X0_Y1
      · exact X1_Y0
      · exact X1_Y1
    exact DFunLike.congr_fun this a

/-! ### Generation -/

theorem xy_eq_β (i j : Fin 2) : xx i * yy j = β prm true (single i j 1) :=
  (MatrixUnits.algHom_single (isSys_xy prm) (xy_sum prm) i j).symm

theorem PQ_eq_β (i j : Fin 3) :
    PS prm i * QS prm j = β prm false (single i j 1, single i j 1) := by
  rw [β_false_apply, MatrixUnits.lin_single, MatrixUnits.lin_single, uS_add_vS]

theorem x0_eq : xx 0 = PS prm 0 * QS prm 2 * (xx 1 * yy 0) + PS prm 1 * QS prm 2 := by
  conv_lhs => rw [← mul_one (xx 0), ← R_171.x_mul_y_add prm]
  simp [PS, QS, mul_add, mul_assoc, yx]

theorem y0_eq : yy 0 = xx 0 * yy 1 * (PS prm 2 * QS prm 0) + PS prm 2 * QS prm 1 := by
  conv_lhs => rw [← one_mul (yy 0), ← R_171.x_mul_y_add prm]
  simp [PS, QS, add_mul, mul_assoc, yx]

theorem x1_eq : xx 1 = xx 1 * yy 0 * (PS prm 0 * QS prm 2) * (xx 1 * yy 0) +
    xx 1 * yy 0 * (PS prm 1 * QS prm 2) := by
  conv_lhs => rw [← mul_one (xx 1), ← R_171.x_mul_y_add prm]
  simp [PS, QS, mul_add, mul_assoc, yx]

theorem y1_eq : yy 1 = xx 0 * yy 1 * (PS prm 2 * QS prm 0) * (xx 0 * yy 1) +
    PS prm 2 * QS prm 1 * (xx 0 * yy 1) := by
  conv_lhs => rw [← one_mul (yy 1), ← R_171.x_mul_y_add prm]
  simp [PS, QS, add_mul, mul_assoc, yx]

theorem e_eq : ee = yy 1 * uS prm 2 2 * xx 1 := by
  simp [uS, PS, QS, mul_assoc, yx, R_171.y_mul_x]

theorem hgen : Algebra.adjoin K (⋃ l, Set.range (β prm l)) = ⊤ := by
  set Ad := Algebra.adjoin K (⋃ l, Set.range (β prm l))
  have hr : ∀ l a, β prm l a ∈ Ad := fun l a =>
    Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, a, rfl⟩)
  have hxy : ∀ i j, xx i * yy j ∈ Ad := fun i j => by rw [xy_eq_β]; exact hr _ _
  have hPQ : ∀ i j, PS prm i * QS prm j ∈ Ad := fun i j => by rw [PQ_eq_β]; exact hr _ _
  have hx0 : xx 0 ∈ Ad := by
    rw [x0_eq]; exact add_mem (mul_mem (hPQ _ _) (hxy _ _)) (hPQ _ _)
  have hy0 : yy 0 ∈ Ad := by
    rw [y0_eq]; exact add_mem (mul_mem (hxy _ _) (hPQ _ _)) (hPQ _ _)
  have hx1 : xx 1 ∈ Ad := by
    rw [x1_eq]
    exact add_mem (mul_mem (mul_mem (hxy _ _) (hPQ _ _)) (hxy _ _)) (mul_mem (hxy _ _) (hPQ _ _))
  have hy1 : yy 1 ∈ Ad := by
    rw [y1_eq]
    exact add_mem (mul_mem (mul_mem (hxy _ _) (hPQ _ _)) (hxy _ _)) (mul_mem (hPQ _ _) (hxy _ _))
  have he : ee ∈ Ad := by
    rw [e_eq]
    refine mul_mem (mul_mem hy1 ?_) hx1
    have : uS prm 2 2 = β prm false (single 2 2 1, 0) :=
      (MatrixUnits.algHomProd_fst (isSys_u prm) (isSys_v prm) (uv_cross prm) (vu_cross prm)
        (uv_sum prm) 2 2).symm
    rw [this]; exact hr _ _
  rw [eq_top_iff]
  rintro s -
  obtain ⟨f, rfl⟩ := R_171.mk_surjective prm s
  induction f using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Ad.algebraMap_mem c
  | grade1 t =>
      cases t with
      | e => exact he
      | x i => fin_cases i; exacts [hx0, hx1]
      | y i => fin_cases i; exacts [hy0, hy1]
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- **`RING_000171` is left hereditary**: every left ideal is projective. -/
theorem projective_ideal (I : Ideal (R_171 prm)) : Module.Projective (R_171 prm) I :=
  CoprodWords.NF.projective_ideal (H K) (β prm) (ES prm) (hE prm) (γ prm) (hγ prm) (hgen prm)
    (fun l => isSemisimpleRing_A K l) I

end SideS

end R_171.Cop

end DartLean
