module

public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Dual + self-injective on the other side ⟹ linearly compact

Onodera's argument (Lam, *Lectures on Modules and Rings*, (19.66)/(19.69), specialised to
`U = M = R`): if every left ideal is a left annihilator, `l(r(L)) = L` (`P_91.left`), and `R` is
right self-injective (`P_80.right`), then `_R R` is linearly compact (`P_170.left`).

Given a finitely solvable system `x ≡ cᵢ (mod Iᵢ)` of left ideals, the right-linear map
`Σ fᵢ ↦ Σ cᵢ fᵢ` on `Σ r(Iᵢ)` is well defined (finite solvability), so it is left multiplication by
some `m` (right self-injectivity); then `(m - cᵢ) r(Iᵢ) = 0`, i.e. `m - cᵢ ∈ l(r(Iᵢ)) = Iᵢ`.
The map is built on the free right module on the pairs `(i, y)`, `y ∈ r(Iᵢ)`, and is extended
from its quotient by the kernel of `(i, y) ↦ y` (which embeds in `Rᵐᵒᵖ`) by injectivity.
(Pitfall: a quotient of a `Submodule` of a `Finsupp` fails `HasQuotient` synthesis — the
`AddCommMonoid` instances don't unify reducibly — hence the free module on pairs.) -/

@[expose] public section

universe u

namespace DartLean

namespace LinearCompactDual

variable {R : Type u} [Ring R]

/-- **Left dual + right self-injective ⟹ left linearly compact** (Onodera). -/
theorem P_170_left_of_P_91_left_of_P_80_right (h91 : P_91.left R) (h80 : P_80.right R) :
    P_170.left R := by
  classical
  intro ι I c hfin
  have hinj : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ := h80
  -- index the generators: pairs `(i, y)` with `y ∈ r(Iᵢ)`
  let J := Σ i : ι, {y : R // ∀ b ∈ I i, b * y = 0}
  let φ : (J →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    Finsupp.linearCombination Rᵐᵒᵖ (fun j : J => MulOpposite.op (j.2 : R))
  let ψ : (J →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    Finsupp.linearCombination Rᵐᵒᵖ (fun j : J => MulOpposite.op (c j.1 * j.2))
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    obtain ⟨x, hx⟩ := hfin (f.support.image Sigma.fst)
    have hψ : ψ f = φ f * MulOpposite.op x -
        f.sum (fun j a => a * MulOpposite.op ((x - c j.1) * j.2)) := by
      apply MulOpposite.unop_injective
      simp [φ, ψ, Finsupp.linearCombination_apply, Finsupp.sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
    rw [hψ, hf, zero_mul, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    change f j * _ = 0
    rw [j.2.property _ (hx j.1 (Finset.mem_image_of_mem _ hj)), MulOpposite.op_zero, mul_zero]
  -- extend `ψ` along the embedding `(J →₀ Rᵐᵒᵖ) ⧸ ker φ ↪ Rᵐᵒᵖ`
  let K : Submodule Rᵐᵒᵖ (J →₀ Rᵐᵒᵖ) := LinearMap.ker φ
  let φ' : ((J →₀ Rᵐᵒᵖ) ⧸ K) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := K.liftQ φ le_rfl
  let ψ' : ((J →₀ Rᵐᵒᵖ) ⧸ K) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := K.liftQ ψ hker
  have hφ' : Function.Injective φ' := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨k, hk⟩ := hinj.out φ' hφ' ψ'
  have key : ∀ i, ∀ y : R, (∀ b ∈ I i, b * y = 0) → (k 1).unop * y = c i * y := by
    intro i y hy
    have h1 := hk (Submodule.Quotient.mk (Finsupp.single (⟨i, ⟨y, hy⟩⟩ : J) 1))
    simp only [φ', ψ', Submodule.liftQ_apply, φ, ψ, Finsupp.linearCombination_single,
      one_smul] at h1
    have h2 : k (MulOpposite.op y) = MulOpposite.op y * k 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [h2] at h1
    simpa using congrArg MulOpposite.unop h1
  refine ⟨(k 1).unop, fun i => ?_⟩
  rw [← SetLike.mem_coe, ← h91 (I i)]
  intro y hy
  rw [sub_mul, key i y hy, sub_self]

end LinearCompactDual

end DartLean
