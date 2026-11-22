module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Rings.R_157.Def
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace DartLean

/-! # `RING_000157 = 𝔽₂[S₄]` is not left serial (`PROP_000077`)

A Krull–Schmidt-free argument using two small representations of `R = 𝔽₂[S₄]`:

* `ρ₁ : R → M₄(𝔽₂)`, the permutation representation on `𝔽₂⁴`, with test vector `e₀`;
* `ρ₂ : R → M₂(𝔽₂)`, `g ↦ [[1, sgn g], [0, 1]]`, with test vector `u₀ = (0, 1)`.

The functional `φ z = (ρ₂ z u₀)₁ = ∑ᵢ (ρ₁ z e₀)ᵢ` is the augmentation. If `R = ⨆ Lᵢ` with each `Lᵢ`
uniserial, then `1 = ∑ xᵢ` with `xᵢ ∈ Lᵢ` and `φ 1 = 1` puts some `e ∈ L := Lᵢ` with `φ e = 1`.
The left ideals `K₁ = {z ∈ L | ρ₁ z e₀ = 0}` and `K₂ = {z ∈ L | ρ₂ z u₀ = 0}` are incomparable:

* `N e ∈ K₁ \ K₂`, where `N` is the sum of the stabilizer `S₃` of `0`: `ρ₁ N = 0` and
  `ρ₂ N = [[0, 1], [0, 0]]`;
* `(1 + g) e ∈ K₂ \ K₁` for `g = (0 1)(2 3)`: `ρ₂ (1 + g) = 0`, while `1 + ρ₁ g` kills no vector of
  odd coordinate sum (its kernel is the `g`-invariant vectors).

(Module-theoretically: `Re` maps onto the fiber product of the permutation module and the sign
extension over the trivial module, whose radical is not a chain.) -/

open Matrix

namespace R_157

/-- The permutation matrix of `g` (columns are the images of basis vectors). -/
def pmat (g : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => if g j = i then 1 else 0

/-- The sign of `g` as an element of `𝔽₂`. -/
def sgn2 (g : Equiv.Perm (Fin 4)) : ZMod 2 := if Equiv.Perm.sign g = 1 then 0 else 1

theorem sgn2_mul (g h : Equiv.Perm (Fin 4)) : sgn2 (g * h) = sgn2 g + sgn2 h := by
  unfold sgn2
  rw [Equiv.Perm.sign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hh | hh <;> simp only [hg, hh] <;> decide

/-- The sign extension `g ↦ [[1, sgn g], [0, 1]]`. -/
def smat (g : Equiv.Perm (Fin 4)) : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, sgn2 g; 0, 1]

/-- The permutation representation as a monoid hom. -/
def pmatHom : Equiv.Perm (Fin 4) →* Matrix (Fin 4) (Fin 4) (ZMod 2) where
  toFun := pmat
  map_one' := by
    ext i j
    simp [pmat, Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext i j
    by_cases hc : g (h j) = i <;> simp [pmat, Matrix.mul_apply, hc]

/-- The sign extension as a monoid hom. -/
def smatHom : Equiv.Perm (Fin 4) →* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun := smat
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smat, sgn2]
  map_mul' g h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smat, sgn2_mul, Matrix.mul_apply, add_comm]

/-- `ρ₁`. -/
noncomputable def ρ₁ : R_157 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  MonoidAlgebra.lift (ZMod 2) _ (Equiv.Perm (Fin 4)) pmatHom

/-- `ρ₂`. -/
noncomputable def ρ₂ : R_157 →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  MonoidAlgebra.lift (ZMod 2) _ (Equiv.Perm (Fin 4)) smatHom

theorem ρ₁_of (g : Equiv.Perm (Fin 4)) : ρ₁ (of g) = pmat g := by
  rw [ρ₁, of, MonoidAlgebra.lift_single, one_smul]
  rfl

theorem ρ₂_of (g : Equiv.Perm (Fin 4)) : ρ₂ (of g) = smat g := by
  rw [ρ₂, of, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The test vector `e₀`. -/
def e₀ : Fin 4 → ZMod 2 := Pi.single 0 1

/-- The test vector `u₀ = (0, 1)`. -/
def u₀ : Fin 2 → ZMod 2 := ![0, 1]

theorem aug_of (g : Equiv.Perm (Fin 4)) :
    (smat g *ᵥ u₀) 1 = ∑ i, (pmat g *ᵥ e₀) i := by
  revert g
  decide +kernel

/-- Both representations see the augmentation on their test vectors. -/
theorem aug_eq (z : R_157) : (ρ₂ z *ᵥ u₀) 1 = ∑ i, (ρ₁ z *ᵥ e₀) i := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Matrix.add_mulVec, ha, hb, Finset.sum_add_distrib]
  | single g c =>
    rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul]
    change ((c • ρ₂ (of g)) *ᵥ u₀) 1 = ∑ i, ((c • ρ₁ (of g)) *ᵥ e₀) i
    rw [ρ₁_of, ρ₂_of, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, aug_of,
      Finset.smul_sum]
    rfl

/-- The left ideal `{z | M z v = 0}` for a ring hom `M` into matrices. -/
def annVec {n : Type*} [Fintype n] [DecidableEq n] (ρ : R_157 →+* Matrix n n (ZMod 2))
    (v : n → ZMod 2) : Ideal R_157 where
  carrier := {z | ρ z *ᵥ v = 0}
  add_mem' {a b} ha hb := by
    change ρ (a + b) *ᵥ v = 0
    change ρ a *ᵥ v = 0 at ha
    change ρ b *ᵥ v = 0 at hb
    rw [map_add, Matrix.add_mulVec, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c z hz := by
    change ρ z *ᵥ v = 0 at hz
    change ρ (c * z) *ᵥ v = 0
    rw [map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

/-- The sum of the stabilizer of `0`. -/
noncomputable def stabSum : R_157 :=
  ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g 0 = 0), of g

theorem pmat_stabSum :
    ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g 0 = 0), pmat g = 0 := by
  decide +kernel

theorem smat_stabSum :
    ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g 0 = 0), smat g = !![0, 1; 0, 0] := by
  decide +kernel

theorem ρ₁_stabSum : ρ₁ stabSum = 0 := by
  rw [stabSum, map_sum]
  simp only [ρ₁_of]
  exact pmat_stabSum

theorem ρ₂_stabSum : ρ₂ stabSum = !![0, 1; 0, 0] := by
  rw [stabSum, map_sum]
  simp only [ρ₂_of]
  exact smat_stabSum

/-- The double transposition `(0 1)(2 3)`. -/
def dt : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

theorem ρ₂_dt : ρ₂ (1 + of dt) = 0 := by
  rw [map_add, map_one, ρ₂_of]
  decide +kernel

theorem pmat_dt_key : ∀ a : Fin 4 → ZMod 2, ∑ i, a i = 1 → (1 + pmat dt) *ᵥ a ≠ 0 := by
  decide +kernel

theorem smat_key : ∀ b : Fin 2 → ZMod 2, b 1 = 1 → !![(0 : ZMod 2), 1; 0, 0] *ᵥ b ≠ 0 := by
  decide +kernel

theorem ρ₁_dt : ρ₁ (1 + of dt) = 1 + pmat dt := by rw [map_add, map_one, ρ₁_of]

end R_157

open R_157 Matrix in
/-- **`RING_000157 = 𝔽₂[S₄]` is not left serial** (`PROP_000077`). -/
@[dart_ring_property]
theorem not_P_77_left_R_157 : ¬ P_77.left R_157 := by
  rintro ⟨ι, f, -, hsup, hchain⟩
  -- find `e` in some summand with augmentation `1`
  obtain ⟨i, e, he, hφ⟩ : ∃ i, ∃ e ∈ f i, (ρ₂ e *ᵥ u₀) 1 = 1 := by
    by_contra! hcon
    have h1 : (1 : R_157) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
    have : ∀ z ∈ ⨆ i, f i, (ρ₂ z *ᵥ u₀) 1 = 0 := by
      intro z hz
      refine Submodule.iSup_induction f (motive := fun z => (ρ₂ z *ᵥ u₀) 1 = 0) hz ?_ ?_ ?_
      · intro j x hx
        rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) ((ρ₂ x *ᵥ u₀) 1) with h | h
        · exact h
        · exact absurd h (hcon j x hx)
      · simp
      · intro x y hx hy
        rw [map_add, Matrix.add_mulVec, Pi.add_apply, hx, hy, add_zero]
    have := this 1 h1
    rw [map_one, Matrix.one_mulVec] at this
    exact absurd this (by decide)
  have ha : ∑ j, (ρ₁ e *ᵥ e₀) j = 1 := by rw [← aug_eq, hφ]
  set K₁ := f i ⊓ annVec ρ₁.toRingHom e₀
  set K₂ := f i ⊓ annVec ρ₂.toRingHom u₀
  have hx₁ : stabSum * e ∈ K₁ := ⟨Ideal.mul_mem_left _ _ he, by
    change ρ₁ (stabSum * e) *ᵥ e₀ = 0
    rw [map_mul, ρ₁_stabSum, zero_mul, Matrix.zero_mulVec]⟩
  have hx₂ : stabSum * e ∉ K₂ := fun h => by
    have h' : ρ₂ (stabSum * e) *ᵥ u₀ = 0 := h.2
    rw [map_mul, ← Matrix.mulVec_mulVec, ρ₂_stabSum] at h'
    exact smat_key _ hφ h'
  have hy₂ : (1 + of dt) * e ∈ K₂ := ⟨Ideal.mul_mem_left _ _ he, by
    change ρ₂ ((1 + of dt) * e) *ᵥ u₀ = 0
    rw [map_mul, ρ₂_dt, zero_mul, Matrix.zero_mulVec]⟩
  have hy₁ : (1 + of dt) * e ∉ K₁ := fun h => by
    have h' : ρ₁ ((1 + of dt) * e) *ᵥ e₀ = 0 := h.2
    rw [map_mul, ← Matrix.mulVec_mulVec, ρ₁_dt] at h'
    exact pmat_dt_key _ ha h'
  rcases hchain i K₁ K₂ inf_le_left inf_le_left with h | h
  · exact hx₂ (h hx₁)
  · exact hy₁ (h hy₂)

end DartLean
