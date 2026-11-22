module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # A concrete model for `RING_000071`, and `m ≠ 0`

DART's description of `RING_000071` carries the side condition `xᵢ² = m ≠ 0`, which is a claim
*about the quotient*, not a relation.  This file proves it by
building the algebra DART is describing and mapping onto it.

The algebra is

`A = 𝔽₂ ⊕ V ⊕ 𝔽₂·m`,  `V = ℕ →₀ 𝔽₂`,  `v·w = B(v, w)·m`,  `V·m = 0`,  `m² = 0`,

where `B` is the **diagonal symmetric bilinear form** `B(v, w) = Σᵢ vᵢwᵢ`.  Since all triple
products vanish, `N = V ⊕ 𝔽₂·m` is a non-unital commutative ring, and `A = Unitization 𝔽₂ N`.
Sending `xᵢ ↦ (eᵢ, 0)` kills every generator of `I₇₁` (`B(eᵢ, eⱼ) = δᵢⱼ`), and sends `x₀²` to
`(0, 1) ≠ 0`; hence `X₀² ∉ I₇₁`, i.e. `m ≠ 0` in `R_71`.

No finite-dimensional target can witness this: any `𝔽₂`-algebra map
killing `I₇₁` which sends a single `xᵢ` to `0` also kills `m = xᵢ²`, so all countably many `xᵢ`
must stay nonzero. -/

/-! ### The diagonal bilinear form -/

/-- `B(v, w) = Σᵢ vᵢwᵢ` on `V = ℕ →₀ 𝔽₂`, via the pointwise product. -/
noncomputable def B71 (v w : ℕ →₀ ZMod 2) : ZMod 2 := (v * w).sum fun _ a => a

theorem B71_comm (v w : ℕ →₀ ZMod 2) : B71 v w = B71 w v := by rw [B71, B71, mul_comm]

theorem B71_add_left (v v' w : ℕ →₀ ZMod 2) : B71 (v + v') w = B71 v w + B71 v' w := by
  rw [B71, B71, B71, add_mul, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]

theorem B71_add_right (v w w' : ℕ →₀ ZMod 2) : B71 v (w + w') = B71 v w + B71 v w' := by
  rw [B71_comm, B71_add_left, B71_comm w v, B71_comm w' v]

@[simp] theorem B71_zero_left (w : ℕ →₀ ZMod 2) : B71 0 w = 0 := by
  rw [B71, zero_mul, Finsupp.sum_zero_index]

@[simp] theorem B71_zero_right (v : ℕ →₀ ZMod 2) : B71 v 0 = 0 := by
  rw [B71_comm, B71_zero_left]

theorem B71_smul_left (r : ZMod 2) (v w : ℕ →₀ ZMod 2) : B71 (r • v) w = r * B71 v w := by
  have hr : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases hr r with rfl | rfl <;> simp

theorem B71_smul_right (r : ZMod 2) (v w : ℕ →₀ ZMod 2) : B71 v (r • w) = r * B71 v w := by
  rw [B71_comm, B71_smul_left, B71_comm]

theorem single_mul_single_ZMod2 (i j : ℕ) :
    (Finsupp.single i (1 : ZMod 2)) * (Finsupp.single j 1)
      = if i = j then Finsupp.single i (1 : ZMod 2) else 0 := by
  ext k
  by_cases hij : i = j
  · subst hij
    simp [Finsupp.mul_apply, Finsupp.single_apply]
  · rw [ite_eq_right hij, Finsupp.mul_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hik : i = k
    · rw [ite_eq_left hik, ite_eq_right (by omega), mul_zero, Finsupp.zero_apply]
    · rw [ite_eq_right hik, zero_mul, Finsupp.zero_apply]

@[simp] theorem B71_single_single (i j : ℕ) :
    B71 (Finsupp.single i (1 : ZMod 2)) (Finsupp.single j 1) = if i = j then 1 else 0 := by
  rw [B71, single_mul_single_ZMod2]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij, Finsupp.sum_single_index rfl]
  · rw [ite_eq_right hij, ite_eq_right hij, Finsupp.sum_zero_index]

/-! ### The non-unital ring `N = V ⊕ 𝔽₂·m` -/

/-- `N = V ⊕ 𝔽₂·m`, the square-zero-cubed part of DART's `RING_000071`. -/
def N71 : Type := (ℕ →₀ ZMod 2) × ZMod 2

namespace N71

/-- The pair `(v, d)` as an element of `N`. -/
def mk (v : ℕ →₀ ZMod 2) (d : ZMod 2) : N71 := (v, d)

/-- The `V`-component. -/
def fst (x : N71) : ℕ →₀ ZMod 2 := Prod.fst x

/-- The `𝔽₂·m`-component. -/
def snd (x : N71) : ZMod 2 := Prod.snd x

theorem ext {x y : N71} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := Prod.ext h1 h2

@[simp] theorem fst_mk (v : ℕ →₀ ZMod 2) (d : ZMod 2) : (mk v d).fst = v := rfl
@[simp] theorem snd_mk (v : ℕ →₀ ZMod 2) (d : ZMod 2) : (mk v d).snd = d := rfl

end N71

noncomputable instance instAddCommGroupN71 : AddCommGroup N71 :=
  inferInstanceAs (AddCommGroup ((ℕ →₀ ZMod 2) × ZMod 2))
noncomputable instance instModuleN71 : Module (ZMod 2) N71 :=
  inferInstanceAs (Module (ZMod 2) ((ℕ →₀ ZMod 2) × ZMod 2))
instance instInhabitedN71 : Inhabited N71 :=
  inferInstanceAs (Inhabited ((ℕ →₀ ZMod 2) × ZMod 2))
noncomputable instance instMulN71 : Mul N71 := ⟨fun x y => N71.mk 0 (B71 x.fst y.fst)⟩

namespace N71

@[simp] theorem mul_fst (x y : N71) : (x * y).fst = 0 := rfl
@[simp] theorem mul_snd (x y : N71) : (x * y).snd = B71 x.fst y.fst := rfl
@[simp] theorem fst_zero : (0 : N71).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : N71).snd = 0 := rfl
@[simp] theorem fst_add (x y : N71) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : N71) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_smul (r : ZMod 2) (x : N71) : (r • x).fst = r • x.fst := rfl
@[simp] theorem snd_smul (r : ZMod 2) (x : N71) : (r • x).snd = r • x.snd := rfl

theorem mk_eq_zero_iff {v : ℕ →₀ ZMod 2} {d : ZMod 2} : mk v d = 0 ↔ v = 0 ∧ d = 0 :=
  ⟨fun h => ⟨by simpa using congrArg fst h, by simpa using congrArg snd h⟩,
   fun h => ext (by simp [h.1]) (by simp [h.2])⟩

end N71

noncomputable instance : NonUnitalCommRing N71 :=
  { instAddCommGroupN71, instMulN71 with
    left_distrib := fun a b c => N71.ext (by simp) (by simp [B71_add_right])
    right_distrib := fun a b c => N71.ext (by simp) (by simp [B71_add_left])
    zero_mul := fun a => N71.ext (by simp) (by simp)
    mul_zero := fun a => N71.ext (by simp) (by simp)
    mul_assoc := fun a b c => N71.ext (by simp) (by simp)
    mul_comm := fun a b => N71.ext (by simp) (by simp [B71_comm a.fst b.fst]) }

noncomputable instance : IsScalarTower (ZMod 2) N71 N71 :=
  ⟨fun r a b => N71.ext (by simp) (by simp [B71_smul_left, smul_eq_mul])⟩

noncomputable instance : SMulCommClass (ZMod 2) N71 N71 :=
  ⟨fun r a b => N71.ext (by simp) (by simp [B71_smul_right, smul_eq_mul])⟩

/-- The model algebra `A = 𝔽₂ ⊕ V ⊕ 𝔽₂·m`. -/
abbrev A71 : Type := Unitization (ZMod 2) N71

/-- The image of `xᵢ` in the model. -/
noncomputable def xA71 (i : ℕ) : A71 := Unitization.inr (N71.mk (Finsupp.single i 1) 0)

/-- The image of `m` in the model. -/
noncomputable def mA71 : A71 := Unitization.inr (N71.mk 0 1)

theorem xA71_mul (i j : ℕ) : xA71 i * xA71 j = if i = j then mA71 else 0 := by
  rw [xA71, xA71, ← Unitization.inr_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij, mA71]
    exact congrArg _ (N71.ext (by simp) (by simp [hij]))
  · rw [ite_eq_right hij,
      show N71.mk (Finsupp.single i 1) 0 * N71.mk (Finsupp.single j 1) 0 = 0 from
        N71.mk_eq_zero_iff.mpr ⟨rfl, by simp [hij]⟩, Unitization.inr_zero]

theorem mA71_mul_xA71 (i : ℕ) : mA71 * xA71 i = 0 := by
  rw [mA71, xA71, ← Unitization.inr_mul,
    show N71.mk 0 1 * N71.mk (Finsupp.single i 1) 0 = 0 from
      N71.mk_eq_zero_iff.mpr ⟨rfl, by simp⟩, Unitization.inr_zero]

theorem mA71_ne_zero : mA71 ≠ 0 := by
  intro h
  have h2 : N71.mk 0 1 = 0 := by
    refine Unitization.inr_injective (R := ZMod 2) (A := N71) ?_
    rw [← mA71, h, Unitization.inr_zero]
  exact one_ne_zero (N71.mk_eq_zero_iff.mp h2).2

/-! ### The evaluation map, and `m ≠ 0` -/

/-- `𝔽₂[x₁, x₂, …] → A`, `xᵢ ↦ (eᵢ, 0)`. -/
noncomputable def evalA71 : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] A71 := aeval xA71

end DartLean
