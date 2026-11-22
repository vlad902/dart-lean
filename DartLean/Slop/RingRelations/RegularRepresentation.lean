module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The left regular representation of a finite-dimensional ring

A ring `A` which is an `n`-dimensional vector space over a field `K`, with left multiplications
`K`-linear (`SMulCommClass A K A`), embeds as a unital subring of `Mₙ(K)`: send `a` to the matrix
of `x ↦ a * x` in a basis.  The map is injective because `a = a * 1`.

Two specialisations: over a finite field the dimension can be read off the cardinality
(`exists_injective_matrix_of_natCard`), and over `ℚ` every ring with a `ℚ`-module structure has
`ℚ`-linear left multiplications (`exists_injective_matrix_rat`).
-/

@[expose] public section

namespace DartLean.RegularRepresentation

/-- **Left regular representation**: an `n`-dimensional `K`-algebra-like ring embeds in
`Mₙ(K)`. -/
theorem exists_injective_matrix {K A : Type*} [Field K] [Ring A] [Module K A]
    [SMulCommClass A K A] {n : ℕ} [Module.Finite K A] (hn : Module.finrank K A = n) :
    ∃ f : A →+* Matrix (Fin n) (Fin n) K, Function.Injective f := by
  let b := Module.finBasisOfFinrankEq K A hn
  refine ⟨(LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp (Module.toModuleEnd K A),
    ?_⟩
  intro x y h
  have h' : Module.toModuleEnd K A x = Module.toModuleEnd K A y :=
    (LinearMap.toMatrixAlgEquiv b).injective h
  simpa using congrArg (fun φ : Module.End K A => φ 1) h'

/-- Over a finite field, an algebra with `|A| = |K|ⁿ` embeds in `Mₙ(K)`. -/
theorem exists_injective_matrix_of_natCard {K A : Type*} [Field K] [Finite K] [Ring A]
    [Algebra K A] [Finite A] {n : ℕ} (h : Nat.card A = Nat.card K ^ n) :
    ∃ f : A →+* Matrix (Fin n) (Fin n) K, Function.Injective f := by
  have : Module.Finite K A := Module.Finite.of_finite
  refine exists_injective_matrix (K := K) ?_
  have h2 := Module.natCard_eq_pow_finrank (K := K) (V := A)
  rw [h] at h2
  exact (Nat.pow_right_injective (Finite.one_lt_card (α := K))) h2.symm

/-- Over `ℚ`, left multiplications are automatically `ℚ`-linear, so any ring with an
`n`-dimensional `ℚ`-module structure embeds in `Mₙ(ℚ)`. -/
theorem exists_injective_matrix_rat {A : Type*} [Ring A] [Module ℚ A] {n : ℕ} (hn0 : 0 < n)
    (hn : Module.finrank ℚ A = n) :
    ∃ f : A →+* Matrix (Fin n) (Fin n) ℚ, Function.Injective f := by
  have : Module.Finite ℚ A := Module.finite_of_finrank_pos (hn ▸ hn0)
  have : SMulCommClass A ℚ A :=
    ⟨fun a q x => by
      change a * (q • x) = q • (a * x)
      exact map_rat_smul (AddMonoidHom.mulLeft a) q x⟩
  exact exists_injective_matrix hn

end DartLean.RegularRepresentation
