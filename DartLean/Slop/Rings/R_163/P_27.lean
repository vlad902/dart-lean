module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_163.P_156
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000163` does not have stable range 1 (`PROP_000027`)

The specialization `toPoly163 : R₁₆₃ → 𝔽₂[X]`, `a₀ ↦ X` and every other variable `↦ 0`, respects
all relations (each relator involves a `c`, `d`, `x_S`, `y_S` letter, or `a`/`b` letters of
positive index).  It is onto, and stable range 1 fails for `𝔽₂[X]` in the witness
`a = 1 + a₀`, `b = a₀²`, `x = 1 + a₀`: `x a + b = 1`, but `1 + X + s X²` is never a unit. -/

/-- Value of a base variable under `toPoly163`: `a₀ ↦ X`, everything else `↦ 0`. -/
noncomputable def polyVal0163 : Gen163 → (ZMod 2)[X]
  | .a 0 => X
  | _ => 0

/-- Value of a level-`n` variable: base variables as above, every `x_S`/`y_S` to `0`. -/
noncomputable def polyValSig163 : ∀ n, Sig163 n → (ZMod 2)[X]
  | 0 => polyVal0163
  | n + 1 => Sum.elim (polyValSig163 n) (fun _ => 0)

/-- Value of a variable of `Σ n, Σₙ`. -/
noncomputable def polyVal163 : Var163 → (ZMod 2)[X]
  | ⟨n, v⟩ => polyValSig163 n v

@[simp] lemma polyVal163_va_zero : polyVal163 (va 0) = X := rfl

@[simp] lemma polyVal163_va_succ (i : ℕ) : polyVal163 (va (i + 1)) = 0 := rfl

@[simp] lemma polyVal163_vb (i : ℕ) : polyVal163 (vb i) = 0 := by cases i <;> rfl

@[simp] lemma polyVal163_vc (i : ℕ) : polyVal163 (vc i) = 0 := by cases i <;> rfl

@[simp] lemma polyVal163_vd (i : ℕ) : polyVal163 (vd i) = 0 := by cases i <;> rfl

@[simp] lemma polyVal163_vx {n : ℕ} (S : Finset (Sig163 n)) : polyVal163 (vx S) = 0 := rfl

@[simp] lemma polyVal163_vy {n : ℕ} (S : Finset (Sig163 n)) : polyVal163 (vy S) = 0 := rfl

/-- The specialization `R₁₆₃ → 𝔽₂[X]`, `a₀ ↦ X`, every other variable `↦ 0`. -/
noncomputable def toPoly163 : R_163 →ₐ[ZMod 2] (ZMod 2)[X] :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) polyVal163, by
    intro p q h
    induction h with
    | tower n v => simp only [g163, FreeAlgebra.lift_ι_apply]; rfl
    | ac n => simp
    | adbc n => simp
    | bd n => simp
    | xa S j => simp
    | xb S j => simp
    | cy S j => simp
    | dy S j => simp
    | xs S s hs => simp
    | sy S s hs => simp⟩

@[simp] lemma toPoly163_v163 (v : Var163) : toPoly163 (v163 v) = polyVal163 v :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem toPoly163_a0 : toPoly163 (v163 (va 0)) = X := by simp

theorem toPoly163_surjective : Function.Surjective toPoly163 := by
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n c =>
    refine ⟨algebraMap (ZMod 2) R_163 c * v163 (va 0) ^ n, ?_⟩
    rw [map_mul, map_pow, toPoly163_a0, AlgHom.commutes, Polynomial.algebraMap_apply]
    simp [Polynomial.C_mul_X_pow_eq_monomial]

/-- **`PROP_000027` (stable range 1) fails for `RING_000163`.** -/
@[dart_ring_property]
theorem not_P_27_R_163 : ¬ P_27 R_163 := by
  have key : ∀ s : (ZMod 2)[X], ¬ IsUnit (1 + X + s * X ^ 2) := by
    intro s hs
    have hdeg : (1 + X + s * X ^ 2 : (ZMod 2)[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hs
    have hzero : (1 + X + s * X ^ 2 : (ZMod 2)[X]).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, coeff_one, coeff_X_one, coeff_mul_X_pow'] at hzero
    simp at hzero
  have h2 : (2 : R_163) = 0 := by
    have := map_ofNat (algebraMap (ZMod 2) R_163) 2
    rw [← this]
    have : (2 : ZMod 2) = 0 := rfl
    rw [this, map_zero]
  refine StableRangeRefute.not_isStableRange1_of_hom toPoly163.toRingHom
    (1 + v163 (va 0)) (v163 (va 0) ^ 2) (1 + v163 (va 0)) ?_ ?_
  · have : (1 + v163 (va 0)) * (1 + v163 (va 0)) + v163 (va 0) ^ 2
        = 1 + 2 * v163 (va 0) + 2 * v163 (va 0) ^ 2 := by noncomm_ring
    rw [this, h2]; simp
  · intro s
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_pow, toPoly163_a0]
    exact key _

end DartLean
