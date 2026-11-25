module

public import DartLean.Slop.ChainConditions.CompositionLength
public import Mathlib.LinearAlgebra.Matrix.Module

@[expose] public section

namespace DartLean

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-! # `DIM_000002` for `M_n(K)`, `K` a division ring: `n` on both sides

`Matrix (Fin n) (Fin n) K` as a left module over itself decomposes, reading a matrix by its
columns, into `n` copies of the "column module" `V := Fin n → K` carrying matrix-vector
multiplication (`Matrix.Module.matrixModule`, pinned down below as `instColumnModule` — a plain,
*non-scoped* instance, so that `Fin n → V` unambiguously resolves to the `Pi`-module of `n`
copies of it rather than the competing `matrixModule` instance one would get by treating the
whole codomain as a single base module): `Φ M := Mᵀ`, read as `Fin n → V` (`Φ M j` is the `j`-th
column of `M`), satisfies `Φ (A * M) = A • Φ M` because both sides compute the same double sum
`∑ k, A i k * M k j`.  `V` itself is a simple module — given `v ≠ 0`, any target `w` is `A • v`
for the matrix supported on the single column of a nonzero entry of `v` — so
`Module.length_pi_of_fintype` totals `n · 1 = n`. -/

/-- **The column module.**  `Fin n → K`, with `A` acting by matrix-vector multiplication
(`Matrix.Module.matrixModule`), pinned down as a plain instance (not the `scoped` one) so that
`Fin n → (Fin n → K)` unambiguously resolves to `n` copies of *this* instance under `Pi.module`. -/
instance instColumnModule : Module (Matrix (Fin n) (Fin n) K) (Fin n → K) :=
  Matrix.Module.matrixModule

theorem instColumnModule_smul_apply (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (i : Fin n) :
    (A • v) i = ∑ j, A i j * v j :=
  Matrix.Module.smul_apply A v i

/-- **The column module `Fin n → K` is simple.**  Given `v ≠ 0` (so `v j₀ ≠ 0` for some `j₀`) and
any target `w`, the matrix `A i j := if j = j₀ then w i / v j₀ else 0` sends `v ↦ w`. -/
theorem isSimpleModule_matrixModule_pi [NeZero n] :
    IsSimpleModule (Matrix (Fin n) (Fin n) K) (Fin n → K) := by
  have hbotne : (⊥ : Submodule (Matrix (Fin n) (Fin n) K) (Fin n → K)) ≠ ⊤ := by
    intro hc
    have h1 : (1 : Fin n → K) ∈ (⊤ : Submodule (Matrix (Fin n) (Fin n) K) (Fin n → K)) :=
      Submodule.mem_top
    have h0 : (1 : Fin n → K) ∈ (⊥ : Submodule (Matrix (Fin n) (Fin n) K) (Fin n → K)) :=
      hc ▸ h1
    have h1eq0 : (1 : Fin n → K) = 0 := (Submodule.mem_bot _).mp h0
    have h1ne : (1 : K) ≠ 0 := one_ne_zero
    exact h1ne (congrFun h1eq0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
  have hnt : Nontrivial (Submodule (Matrix (Fin n) (Fin n) K) (Fin n → K)) := ⟨⊥, ⊤, hbotne⟩
  refine (isSimpleModule_iff _ _).mpr { eq_bot_or_eq_top := fun W => ?_ }
  rcases eq_or_ne W ⊥ with rfl | hW
  · exact Or.inl rfl
  · refine Or.inr (eq_top_iff.mpr fun w _ => ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    have hj₀' : v j₀ ≠ 0 := hj₀
    have hA : (Matrix.of fun i j => if j = j₀ then w i * (v j₀)⁻¹ else 0 :
        Matrix (Fin n) (Fin n) K) • v = w := by
      ext i
      rw [instColumnModule_smul_apply]
      rw [Finset.sum_eq_single j₀]
      · change (if j₀ = j₀ then w i * (v j₀)⁻¹ else 0) * v j₀ = w i
        rw [ite_eq_left rfl, mul_assoc, inv_mul_cancel₀ hj₀', mul_one]
      · intro k _ hk
        change (if k = j₀ then w i * (v j₀)⁻¹ else 0) * v k = 0
        rw [ite_eq_right hk, zero_mul]
      · simp
    rw [← hA]
    exact W.smul_mem _ hvW

/-- **Reading `M_n(K)`, as a left module over itself, by columns.**  `Φ M := fun j i => M i j`
(the transpose, spelled out as a raw function rather than via `Matrix.transpose`/`ᵀ` — so that the
codomain elaborates as the bare Pi type `Fin n → (Fin n → K)`, avoiding a spurious detour back
through the `Matrix`-as-ring-module `SMul` instance), viewed as `Fin n → (Fin n → K)` (the
`Pi`-module of `n` copies of `instColumnModule`), is `Matrix (Fin n) (Fin n) K`-linear:
`Φ (A * M) j i = (A * M) i j = ∑ k, A i k * M k j`, exactly `instColumnModule`'s definition of
`(A • Φ M) j i`, so both sides agree by `rfl`. -/
def matrixColumnEquiv (n : ℕ) (K : Type*) [DivisionRing K] :
    Matrix (Fin n) (Fin n) K ≃ₗ[Matrix (Fin n) (Fin n) K] (Fin n → (Fin n → K)) where
  toFun M := fun j i => M i j
  invFun v := Matrix.of fun i j => v j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' A M := by
    funext j i
    change (A * M) i j = ∑ k, A i k * M k j
    rw [Matrix.mul_apply]

/-- **`ℓ(M_n(K)) = n`**, `K` a division ring. -/
theorem length_matrix_eq_of_divisionRing [NeZero n] :
    Module.length (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K) = n := by
  rw [(matrixColumnEquiv n K).length_eq,
    Module.length_pi_of_fintype (Matrix (Fin n) (Fin n) K) (fun _ : Fin n => (Fin n → K))]
  rw [Finset.sum_congr rfl (fun i _ => Module.length_eq_one_iff.mpr
    (isSimpleModule_matrixModule_pi (n := n) (K := K)))]
  simp

alias length_matrix_eq_of_field := length_matrix_eq_of_divisionRing

/-- Transposing and applying the opposite-ring operation entrywise gives the analogous
length formula on the right. -/
theorem length_matrix_op_eq_of_divisionRing [NeZero n] :
    Module.length (Matrix (Fin n) (Fin n) K)ᵐᵒᵖ (Matrix (Fin n) (Fin n) K)ᵐᵒᵖ = n := by
  rw [← length_eq_of_ringEquiv (RingEquiv.mopMatrix (m := Fin n) (α := K))]
  exact length_matrix_eq_of_divisionRing

alias length_matrix_op_eq_of_field := length_matrix_op_eq_of_divisionRing

end DartLean
