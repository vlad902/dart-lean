module

public import DartLean.Slop.Rings.R_101678.MatrixBimodule
public import DartLean.Slop.Rings.R_101678.PolynomialBlocks
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! # The lower polynomial action on the combined triangular bimodule -/

namespace DartLean.R_101678

noncomputable section

open Polynomial MulOpposite
open DartLean.Triangular

/-- Monic irreducible polynomials away from the distinguished denominator X. -/
abbrev SpectatorIndex := {p : ℚ[X] // p.Monic ∧ Irreducible p ∧ p ≠ X}

/-- Combine the two main bimodules and all residue-field tests. -/
abbrev LowerModule (A P D : Type*) [Ring A] [Algebra ℚ A] :=
  P × D × (∀ p : SpectatorIndex, Spectator p.val A)

namespace LowerModule

variable {A P D : Type*} [Ring A] [Algebra ℚ A]
  [AddCommGroup P] [AddCommGroup D]
  [Module ℚ[X]ᵐᵒᵖ P] [Module ℚ[X]ᵐᵒᵖ D]

theorem x_injective
    (hp : Function.Injective (fun f : P ↦ op (X : ℚ[X]) • f))
    (hd : Function.Injective (fun f : D ↦ op (X : ℚ[X]) • f)) :
    Function.Injective (fun f : LowerModule A P D ↦ op (X : ℚ[X]) • f) := by
  intro a b h
  apply Prod.ext
  · exact hp (congrArg Prod.fst h)
  apply Prod.ext
  · exact hd (congrArg (fun v ↦ v.2.1) h)
  funext p
  let : Fact (Irreducible p.val) := ⟨p.property.2.1⟩
  exact Spectator.x_injective p.property.1 p.property.2.2
    (congrArg (fun v ↦ v.2.2 p) h)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Ring A] [Algebra ℚ A] in
/-- Read the right matrix action one row at a time. -/
theorem matrix_smul_row {M : Type*} [AddCommGroup M] [Module ℚ[X]ᵐᵒᵖ M]
    (T : Matrix ι ι ℚ[X]) (v : MatrixBimodule ι A ℚ[X] M) (i : ι) :
    (op T • v) i = polyRowMul T (v i) := rfl

theorem det_eq_C_mul_X_pow [Nontrivial A] (T : Matrix ι ι ℚ[X])
    (h : Function.Injective
      (fun v : MatrixBimodule ι A ℚ[X] (LowerModule A P D) ↦ op T • v)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ m : ℕ, T.det = C c * X ^ m := by
  classical
  apply det_eq_C_mul_X_pow_of_spectators (B := A) T
  intro p hm hi hne v w hvw
  let q : SpectatorIndex := ⟨p, hm, hi, hne⟩
  let embed : Spectator p A →ₗ[ℚ[X]ᵐᵒᵖ] LowerModule A P D :=
    (0 : Spectator p A →ₗ[ℚ[X]ᵐᵒᵖ] P).prod
      ((0 : Spectator p A →ₗ[ℚ[X]ᵐᵒᵖ] D).prod
        (LinearMap.single ℚ[X]ᵐᵒᵖ (fun q : SpectatorIndex ↦ Spectator q.val A) q))
  have hembed (x : Spectator p A) : (embed x).2.2 q = x := by
    simp [embed]
  let lift (u : ι → Spectator p A) : MatrixBimodule ι A ℚ[X] (LowerModule A P D) :=
    fun _ j ↦ embed (u j)
  have hlift (u : ι → Spectator p A) : op T • lift u = lift (polyRowMul T u) := by
    funext i j
    change (∑ k, op (T k j) • embed (u k)) = embed (∑ k, op (T k j) • u k)
    simp
  have heq : lift v = lift w := h (by
    change op T • lift v = op T • lift w
    rw [hlift, hlift]
    exact congrArg lift hvw)
  funext j
  have hj := congrArg (fun a : MatrixBimodule ι A ℚ[X] (LowerModule A P D) ↦ (a j j).2.2 q) heq
  simpa only [lift, hembed] using hj

theorem matrix_smul_injective (T : Matrix ι ι ℚ[X]) {c : ℚ} {m : ℕ}
    (hc : c ≠ 0) (hdet : T.det = C c * X ^ m)
    (hp : Function.Injective (fun f : P ↦ op (X : ℚ[X]) • f))
    (hd : Function.Injective (fun f : D ↦ op (X : ℚ[X]) • f)) :
    Function.Injective
      (fun v : MatrixBimodule ι A ℚ[X] (LowerModule A P D) ↦ op T • v) := by
  intro v w h
  funext i
  apply polyRowMul_injective T hc hdet (x_injective (A := A) hp hd)
  exact congrFun h i

omit [Ring A] [Algebra ℚ A] in
theorem matrix_smul_clear {M : Type*} [AddCommGroup M] [Module ℚ[X]ᵐᵒᵖ M]
    (T : Matrix ι ι ℚ[X]) {c : ℚ} {m : ℕ} (hc : c ≠ 0) (hdet : T.det = C c * X ^ m)
    (v : MatrixBimodule ι A ℚ[X] M) :
    ∃ u : MatrixBimodule ι A ℚ[X] M, op T • u = fun i j ↦ op ((X : ℚ[X]) ^ m) • v i j := by
  choose rows hrows using fun i ↦ polyRowMul_clear T hc hdet (v i)
  exact ⟨rows, funext hrows⟩

end LowerModule

end
end DartLean.R_101678
