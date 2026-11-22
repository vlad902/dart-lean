module

public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Rings.R_75.Def
public import DartLean.Slop.Framework.StarChirality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Quaternion

namespace DartLean

namespace R_75

/-! # `RING_000075` (the Lipschitz quaternions) is not quasi-duo

DART's reason is *"the citation shows `R/(3)` is a matrix ring, which cannot be duo"*.  The
isomorphism `ℍ[𝔽₃] ≅ M₂(𝔽₃)` is not built here; instead the **simple module** it predicts is
written down directly, as the pair of `𝔽₃`-linear forms

`ν₁(a + bi + cj + dk) = -a + b + d`,  `ν₂(a + bi + cj + dk) = -a + c - d`  (mod `3`),

which is the reduction of `ℍ[ℤ]` modulo the left ideal `ℍ[ℤ]·(1+i+j)` (the element `1+i+j` has
norm `3`).  Left multiplication acts on the pair `(ν₁, ν₂)` through the `2 × 2` matrix

`ρ(p + qi + rj + sk) = [[p+q-r, q+r-s], [q+r+s, p-q+r]]`  (mod `3`),

i.e. `ν(y·x) = ρ(y)·ν(x)` (`nu_mul`), and `ρ` is *surjective* onto `M₂(𝔽₃)`, which is what makes
`I₉₆ = ker ν` a **maximal** left ideal.  It is not two-sided: `α = 1 + i + j ∈ I₉₆` but
`ν(α·i) = (1, 0) ≠ 0`, matching DART's computation `α i = ((i + 2j - 2k)/3)·α`.

Everything below is elementary integer arithmetic modulo `3` — no matrix ring, no Wedderburn,
no Smith normal form. -/

/-- The first coordinate of the reduction `ℍ[ℤ] ↠ ℍ[ℤ]/ℍ[ℤ](1+i+j) ≅ 𝔽₃²`. -/
def nu1 (x : Quaternion ℤ) : ZMod 3 := ((-x.re + x.imI + x.imK : ℤ) : ZMod 3)

/-- The second coordinate of the reduction. -/
def nu2 (x : Quaternion ℤ) : ZMod 3 := ((-x.re + x.imJ - x.imK : ℤ) : ZMod 3)

/-- The `(1,1)` entry of the matrix by which `y` acts on `(ν₁, ν₂)`. -/
def rho11 (y : Quaternion ℤ) : ZMod 3 := ((y.re + y.imI - y.imJ : ℤ) : ZMod 3)
/-- The `(1,2)` entry. -/
def rho12 (y : Quaternion ℤ) : ZMod 3 := ((y.imI + y.imJ - y.imK : ℤ) : ZMod 3)
/-- The `(2,1)` entry. -/
def rho21 (y : Quaternion ℤ) : ZMod 3 := ((y.imI + y.imJ + y.imK : ℤ) : ZMod 3)
/-- The `(2,2)` entry. -/
def rho22 (y : Quaternion ℤ) : ZMod 3 := ((y.re - y.imI + y.imJ : ℤ) : ZMod 3)

private theorem h3 : (3 : ZMod 3) = 0 := by decide

@[simp] theorem nu1_add (x y : Quaternion ℤ) : nu1 (x + y) = nu1 x + nu1 y := by
  simp only [nu1, re_add, imI_add, imK_add]
  push_cast
  ring

@[simp] theorem nu2_add (x y : Quaternion ℤ) : nu2 (x + y) = nu2 x + nu2 y := by
  simp only [nu2, re_add, imJ_add, imK_add]
  push_cast
  ring

@[simp] theorem nu1_zero : nu1 0 = 0 := by simp [nu1]
@[simp] theorem nu2_zero : nu2 0 = 0 := by simp [nu2]

@[simp] theorem nu1_sub (x y : Quaternion ℤ) : nu1 (x - y) = nu1 x - nu1 y := by
  have h := nu1_add (x - y) y
  rw [sub_add_cancel] at h
  rw [h]; ring

@[simp] theorem nu2_sub (x y : Quaternion ℤ) : nu2 (x - y) = nu2 x - nu2 y := by
  have h := nu2_add (x - y) y
  rw [sub_add_cancel] at h
  rw [h]; ring

/-- **`ν(y·x) = ρ(y)·ν(x)`**, first coordinate.  The two sides differ by `3·(q a + r d)` as
integer polynomials, which vanishes mod `3`. -/
theorem nu1_mul (y x : Quaternion ℤ) :
    nu1 (y * x) = rho11 y * nu1 x + rho12 y * nu2 x := by
  simp only [nu1, nu2, rho11, rho12, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imK_mul]
  push_cast
  linear_combination ((y.imI : ZMod 3) * (x.re : ZMod 3)
    + (y.imJ : ZMod 3) * (x.imK : ZMod 3)) * h3

/-- **`ν(y·x) = ρ(y)·ν(x)`**, second coordinate. -/
theorem nu2_mul (y x : Quaternion ℤ) :
    nu2 (y * x) = rho21 y * nu1 x + rho22 y * nu2 x := by
  simp only [nu1, nu2, rho21, rho22, Quaternion.re_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  push_cast
  linear_combination ((y.imJ : ZMod 3) * (x.re : ZMod 3)
    - (y.imI : ZMod 3) * (x.imK : ZMod 3)) * h3

/-- The left ideal `ker ν = ℍ[ℤ]·(1+i+j)`. -/
def I96 : Ideal (Quaternion ℤ) where
  carrier := {x | nu1 x = 0 ∧ nu2 x = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3', h4⟩
    exact ⟨by rw [nu1_add, h1, h3', add_zero], by rw [nu2_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨nu1_zero, nu2_zero⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    rw [smul_eq_mul]
    exact ⟨by rw [nu1_mul, h1, h2]; ring, by rw [nu2_mul, h1, h2]; ring⟩

theorem mem_I96 {x : Quaternion ℤ} : x ∈ I96 ↔ nu1 x = 0 ∧ nu2 x = 0 := Iff.rfl

theorem nu1_one : nu1 1 = 2 := by decide +kernel

theorem one_notMem_I96 : (1 : Quaternion ℤ) ∉ I96 := by
  intro h
  rw [mem_I96, nu1_one] at h
  exact absurd h.1 (by decide)

/-- **`ρ` is surjective**, in the only form needed: every nonzero `ν`-value can be moved to
`ν(1) = (2, 2)` by some `ρ(y)`.  Checked by `decide` over the `9 × 81` possibilities. -/
theorem exists_rho (u v : ZMod 3) (huv : ¬(u = 0 ∧ v = 0)) :
    ∃ p q r s : ZMod 3, (p + q - r) * u + (q + r - s) * v = 2 ∧
      (q + r + s) * u + (r + p - q) * v = 2 := by
  revert huv
  revert u v
  decide


/-- The quaternion with the given residues as coordinates. -/
def y96 (p q r s : ZMod 3) : Quaternion ℤ :=
  ⟨(p.val : ℤ), (q.val : ℤ), (r.val : ℤ), (s.val : ℤ)⟩

@[simp] theorem rho11_y96 (p q r s : ZMod 3) : rho11 (y96 p q r s) = p + q - r := by
  simp only [rho11, y96]
  push_cast
  simp

@[simp] theorem rho12_y96 (p q r s : ZMod 3) : rho12 (y96 p q r s) = q + r - s := by
  simp only [rho12, y96]
  push_cast
  simp

@[simp] theorem rho21_y96 (p q r s : ZMod 3) : rho21 (y96 p q r s) = q + r + s := by
  simp only [rho21, y96]
  push_cast
  simp

@[simp] theorem rho22_y96 (p q r s : ZMod 3) : rho22 (y96 p q r s) = r + p - q := by
  simp only [rho22, y96]
  push_cast
  simp
  ring

theorem nu2_one : nu2 (1 : Quaternion ℤ) = 2 := by decide +kernel

/-- For `x ∉ I₉₆` there is a `y` with `1 - y·x ∈ I₉₆`. -/
theorem exists_mul_sub_one_mem {x : Quaternion ℤ} (hx : x ∉ I96) :
    ∃ y : Quaternion ℤ, 1 - y * x ∈ I96 := by
  obtain ⟨p, q, r, s, hp, hq⟩ := exists_rho (nu1 x) (nu2 x) (fun h => hx (mem_I96.mpr h))
  refine ⟨y96 p q r s, ?_, ?_⟩
  · rw [nu1_sub, nu1_mul, rho11_y96, rho12_y96, hp, nu1_one, sub_self]
  · rw [nu2_sub, nu2_mul, rho21_y96, rho22_y96, hq, nu2_one, sub_self]

/-- **`I₉₆` is a maximal left ideal of `ℍ[ℤ]`.** -/
theorem I96_isMaximal : I96.IsMaximal := by
  refine ⟨⟨fun htop => one_notMem_I96 (htop ▸ Submodule.mem_top), ?_⟩⟩
  intro J hJ
  obtain ⟨x, hxJ, hxI⟩ := IsConcreteLE.exists_of_lt hJ
  obtain ⟨y, hy⟩ := exists_mul_sub_one_mem hxI
  have hyx : y * x ∈ J := J.mul_mem_left y hxJ
  have h1 : (1 : Quaternion ℤ) ∈ J := by
    have := J.add_mem (hJ.le hy) hyx
    simpa using this
  exact Ideal.eq_top_of_isUnit_mem J h1 isUnit_one

/-- `α = 1 + i + j`, of norm `3`. -/
def alpha96 : Quaternion ℤ := ⟨1, 1, 1, 0⟩

/-- `α ∈ I₉₆`: `ν₁(α) = -1 + 1 + 0 = 0` and `ν₂(α) = -1 + 1 - 0 = 0`. -/
theorem alpha_mem : alpha96 ∈ I96 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `α · i ∉ I₉₆`: its first coordinate is `ρ₁₁(α)·ν₁(i) + ρ₁₂(α)·ν₂(i) = 1·1 + 2·0 = 1`. -/
theorem alpha_mul_i_notMem : alpha96 * DartLean.R_75_qI ∉ I96 := by
  intro h
  have h1 := h.1
  rw [nu1_mul] at h1
  revert h1
  decide +kernel

end R_75

/-- **`PROP_000096` ("quasi-duo") fails for `RING_000075` on the left.** -/
@[dart_ring_property]
theorem not_P_96_left_R_75 : ¬ P_96.left R_75 := fun h =>
  R_75.alpha_mul_i_notMem
    (h R_75.I96 R_75.I96_isMaximal _ R_75.alpha_mem DartLean.R_75_qI)

/-- **`PROP_000096` fails on the right too**, by quaternion conjugation (`PROP_000163`). -/
@[dart_ring_property]
theorem not_P_96_right_R_75 : ¬ P_96.right R_75 :=
  RingProperty.not_right_of_starRing (R := R_75)
    (by change StarRing (Quaternion ℤ); infer_instance) not_P_96_left_R_75

end DartLean
