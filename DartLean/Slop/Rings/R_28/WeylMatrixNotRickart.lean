module

public import DartLean.Slop.OreExtension.WeylAlgebraField
public import DartLean.Slop.Rings.R_28.MatrixNotRickart

@[expose] public section

namespace DartLean

universe u

/-! # `M₂(A₁(K)[x; weylD δ])` is not left Rickart

With `B = A₁(K)[x; weylD δ]`, `a = x`, `b = p` (the variable of `A₁(K)`, a `weylD δ`-constant):
`x p = p x`; the left kernel of `(x, p)ᵀ` is `B (p, −x)`
(`DiffPoly.exists_of_mul_X_add_mul_C_eq_zero`); and `1 ∉ pB + xB`, because the involution
`q ↦ q, p ↦ −p, x ↦ −x` turns `p u − x v = 1` into `(−u*) p + v* x = 1`, which has constant
term `(…) p = 1`, impossible (`p` has no left inverse in `A₁(K)`). -/

namespace WeylK

open DiffPoly

variable {K : Type u} [Field K] (δ : RingDerivation K)

theorem noZeroDivisors_weylD : NoZeroDivisors (DiffPoly (weylD δ)) := by
  have : NoZeroDivisors (A1 K) := DiffPoly.noZeroDivisors
  exact DiffPoly.noZeroDivisors

/-- `1 ∉ p B + x B`. -/
theorem C_mul_sub_X_mul_ne_one (u v : DiffPoly (weylD δ)) :
    C (weylD δ) (X (dq K)) * u - X (weylD δ) * v ≠ 1 := by
  intro h
  have hσd := invφ_comm_of (weylD δ) (fun a => ⟨_, weylD_C δ a⟩) (weylD_X δ)
  let ψ := starφ (weylD δ) (invφ (dq K)) hσd
  have hψ := congrArg (fun r => (ψ r).unop) h
  simp only [map_sub, map_mul, map_one, MulOpposite.unop_sub, MulOpposite.unop_mul,
    MulOpposite.unop_one, ψ, starφ_C, starφ_X, invφ_X, MulOpposite.unop_op, map_neg] at hψ
  refine mul_C_add_mul_X_ne_one (weylD_X δ) (fun a => DiffPoly.mul_X_ne_one a)
    (-(ψ u).unop) ((ψ v).unop) ?_
  rw [← hψ]
  simp only [ψ]
  noncomm_ring

/-- **`M₂(A₁(K)[x; weylD δ])` is not left Rickart.** -/
theorem not_P_72_left_matrix_weylD :
    ¬ P_72.left (Matrix (Fin 2) (Fin 2) (DiffPoly (weylD δ))) := by
  have := noZeroDivisors_weylD δ
  have : NoZeroDivisors (A1 K) := DiffPoly.noZeroDivisors
  have hp0 : X (dq K) ≠ 0 := X_ne_zero
  refine not_P_72_left_matrix_of (X (weylD δ)) (C (weylD δ) (X (dq K))) ?_ ?_ ?_
    (C_mul_sub_X_mul_ne_one δ)
  · exact fun h => hp0 (C_injective _ (by rw [h, map_zero]))
  · rw [X_mul_C, weylD_X, map_zero, add_zero]
  · intro r₁ r₂ h
    obtain ⟨s, hs₂, hs₁⟩ := exists_of_mul_X_add_mul_C_eq_zero hp0 (weylD_X δ) h
    exact ⟨-s, by rw [hs₁, neg_mul], by rw [hs₂, neg_mul, neg_neg]⟩

end WeylK

end DartLean
