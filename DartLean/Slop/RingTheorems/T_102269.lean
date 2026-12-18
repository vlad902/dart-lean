module

public import DartLean.Slop.RingTheorems.T_102269.Chain

@[expose] public section

/-! # `T_102269` — left FPF ∧ left ACC principal ⟹ finite left uniform dimension

**Statement** (`T_102269/LOG.yaml`, side code 2 throughout): a left FPF ring with ACC on
principal left ideals has finite left uniform dimension. The two hypotheses are each needed:
DaRT's `RING_000057` (FPF) and `RING_000062` (ACC principal) have infinite uniform dimension.

**Source.** This project's own argument. No published source for this implication is known, so
no citation is given.

**Proof sketch** (left modules throughout; `E` the injective hull of `R`, `Q = End E / Δ` with
`Δ` the maps with essential kernel, `[r] ∈ Q` the class of right multiplication by `r`).

1. If the left uniform dimension is infinite, `Q` has infinitely many orthogonal nonzero
   central idempotents `pₙ` (`exists_central_orthogonal`, via the existing
   `FPFHullDimension` and `FPFHullFiniteType` arguments). Lift them to orthogonal idempotents
   `Pₙ` of `End E`.
2. *Clearing* (`exists_unit_clearing`). One automorphism of `E` sends `1` and any finite list of
   points of `E` into `R`: the trace of the left FPF ring on the span of the list, combined with
   the existing trace assembly over the simple quotients of `Q`.
3. *Non-radical values* (`exists_unit_nonradical`). Let `T = {a | [a] pₙ = 0}`, a two-sided
   ideal. The FPF trace on `R + R Pₙ 1` gives a map `g` with `g Pₙ 1 = bₖ ∈ R` outside the
   Jacobson radical of `T`. If the clearing automorphism `U` of `Pₙ 1` already gives such a
   value, take `Fₙ = U`. Otherwise `Fₙ = g + [s] U` for `s` with `[g][U]⁻¹ + [s]` a unit
   (`exists_isUnit_add`, patched from `exists_unit_add` at the simple quotients). Either way
   `Fₙ` is an automorphism with `Fₙ Pₙ 1 = bₙ ∈ R` outside `jacobson T`, so some
   `xₙ = yₙ bₙ ∈ R ∩ Fₙ Pₙ E` makes `1 + xₙ` left non-invertible modulo `T`.
4. The `Uₙ = Fₙ Pₙ E` are independent (`iSupIndep_range`: the operator
   `1 - ∑ Pⱼ + ∑ Fⱼ Pⱼ` is an automorphism for finitely many `j`). Prescribe
   `Y = 1 + X₀ + ⋯ + Xₙ` on `Uₙ` (`Xⱼ` extends right multiplication by `xⱼ`), extend to `E` and
   set `yₖ = (Y - X₀ - ⋯ - X_{k-1}) 1`. Then `yₙ = (1 + xₙ) yₙ₊₁`, and `yₙ₊₁ = r yₙ` would give
   `[r (1 + xₙ)] pₙ = pₙ` because `Y - X₀ - ⋯ - Xₙ` is the identity on `Uₙ` and `pₙ` is central.
5. All `yₖ` lie in `R y₀ + R`. Clearing `1` and `y₀` by one automorphism gives a strictly
   ascending chain of principal left ideals of `R`, contradicting ACC principal.

**Notes on the proof.** Only the automorphisms `Fₙ` need to clear `Pₙ 1` (not `1`); the radical
is taken in `R` modulo `T` with Mathlib's `Ideal.jacobson` instead of in `R / Z(R)`; and the proof
uses the coset correction `exists_unit_add` patched over central selectors in place of a
matrix-stalk perturbation. The final contradiction uses injectivity of one clearing automorphism,
so no stalk-level information is needed for the chain.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- **T_102269**: a left FPF ring with ACC on principal left ideals has finite left uniform
dimension. -/
@[dart_ring_theorem]
theorem T_102269 : P_79.left R ∧ P_88.left R → P_85.left R := fun ⟨h79, h88⟩ =>
  FPFACCP.P_85_left_of_P_88_left h79 h88

/-- The mirror: a right FPF ring with ACC on principal right ideals has finite right uniform
dimension. -/
theorem T_102269_right : P_79.right R ∧ P_88.right R → P_85.right R :=
  T_102269 (R := Rᵐᵒᵖ)

end DartLean
