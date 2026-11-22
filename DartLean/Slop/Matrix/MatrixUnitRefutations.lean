module

public import DartLean.Slop.Endomorphism.EndFinsupp
public import DartLean.RingProperties.P_43.Def
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

namespace DartLean

/-! # The `ℚ`-model matrix units `E_{ij}`, and the `PROP_000043` refutation

Several DART rings are realized in this repo as subrings of `R_15 = Module.End ℚ (ℕ →₀ ℚ)`
containing the matrix units `E_{ij}` (for `i ≤ j`, which is all that upper triangular
`RING_000176` provides): `RING_000173` (`ℚ + FM_ω(ℚ)`), `RING_000174` (`RCFM_ω(ℚ)`),
`RING_000176` (`T_ω(ℚ)`), `RING_000093`, `RING_000070`.  This file defines the units themselves
and their product law.

**The refutations built on them live in `DartLean/Slop/Matrix/AbstractMatrixUnitRefutations.lean`**,
stated for matrix units *in the ring itself* (`AbstractMatrixUnits.UpperMatrixUnits`) with no
ring hom and no injectivity hypothesis.  Each of the rings above supplies such a system directly
— see its `MatrixUnits.lean` — so nothing routes through `φ` any more.

What stays here is `PROP_000043` (`R` is infinite), which is the one fact that is genuinely
cheaper in the model: it needs only that the units `E_{0,n}` are *in the range* of some ring hom,
with no injectivity and no relations transported back to `R`, so the abstract form would be
strictly *more* demanding.  Its witness is the infinitely many distinct `E_{0,n}`.
-/

namespace MatrixUnits

open EndFinsupp

/-- The matrix unit `E_{ij} : eⱼ ↦ eᵢ`, as an endomorphism of `V = ℕ →₀ ℚ`. -/
noncomputable def mu (i j : ℕ) : Module.End ℚ (ℕ →₀ ℚ) := rankOne j (Finsupp.single i (1 : ℚ))

theorem mu_apply_single (i j m : ℕ) :
    mu i j (Finsupp.single m (1 : ℚ)) = if m = j then Finsupp.single i (1 : ℚ) else 0 := by
  by_cases h : m = j
  · subst h; rw [mu, rankOne_single_self, ite_eq_left rfl]
  · rw [mu, rankOne_single_of_ne h, ite_eq_right h]

theorem mu_mul (i j k l : ℕ) : mu i j * mu k l = if j = k then mu i l else 0 := by
  rw [mu, mu, rankOne_mul, Finsupp.single_apply]
  by_cases h : j = k
  · subst h
    simp [mu]
  · rw [ite_eq_right h, ite_eq_right (fun hk : k = j => h hk.symm), zero_smul, rankOne_eq_zero_iff.mpr rfl]

theorem mu_ne_zero (i j : ℕ) : mu i j ≠ 0 := fun h =>
  Finsupp.single_ne_zero.mpr one_ne_zero (rankOne_eq_zero_iff.mp h)

theorem mu_injective_right (i : ℕ) : Function.Injective (mu i) := by
  intro j j' h
  by_contra hne
  have h1 : mu i j (Finsupp.single j (1 : ℚ)) = mu i j' (Finsupp.single j (1 : ℚ)) := by rw [h]
  rw [mu_apply_single, mu_apply_single, ite_eq_left rfl, ite_eq_right hne] at h1
  exact Finsupp.single_ne_zero.mpr one_ne_zero h1

/-! ## The generic refutations -/

universe u

variable {R : Type u} [Ring R] (φ : R →+* Module.End ℚ (ℕ →₀ ℚ))

/-- `PROP_000043`: a ring carrying all the matrix units `E_{0,n}` is infinite. -/
theorem infinite_of_matrixUnits (hE : ∀ i j : ℕ, i < j → mu i j ∈ Set.range φ) : Infinite R := by
  classical
  set f : ℕ → R := fun n => (hE 0 (n + 1) (Nat.succ_pos n)).choose with hf
  have hfspec : ∀ n, φ (f n) = mu 0 (n + 1) := fun n =>
    (hE 0 (n + 1) (Nat.succ_pos n)).choose_spec
  refine Infinite.of_injective f fun n m h => ?_
  have h1 : mu 0 (n + 1) = mu 0 (m + 1) := by rw [← hfspec n, ← hfspec m, h]
  exact Nat.succ_injective (mu_injective_right 0 h1)

theorem not_P_43_of_matrixUnits (hE : ∀ i j : ℕ, i < j → mu i j ∈ Set.range φ) :
    ¬ P_43 R := by
  have := infinite_of_matrixUnits φ hE
  dsimp [P_43]
  exact not_finite_iff_infinite.mpr this

end MatrixUnits

end DartLean
