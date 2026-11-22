module

public import DartLean.Slop.CommutativeAlgebra.CuspDimensionDrop

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

/-! # A zero divisor in the completion forces the Krull dimension to drop

The node analogue of `CuspDimensionDrop.lean`: if the `𝔪`-adic completion `Â` of a Noetherian
local ring `A` contains nonzero `a, b` with `a * b = 0` (for instance `Â ≅ K[[ζ₁,ζ₂,ζ₃]]/(ζ₁ζ₂)`),
then `Â` is not a domain, hence not regular, hence (Stacks 07NY) `A` is not regular, so
`dim A < emb.dim A`. -/

/-- **A ring with a nontrivial zero divisor is not a regular local ring** (regular local rings
are domains). -/
theorem not_isRegularLocalRing_of_mul_eq_zero {A : Type u} [CommRing A] {a b : A}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) : ¬ IsRegularLocalRing A := by
  intro hreg
  have : IsDomain A := isDomain_of_isRegularLocalRing A
  exact (mul_ne_zero ha hb) hab

/-- **A zero divisor in the completion bounds the dimension of the ring.**  If the `𝔪`-adic
completion of a Noetherian local ring `A` contains nonzero `a, b` with `a * b = 0`, then `A` is
not regular (Stacks 07NY), so `dim A < emb.dim A`. -/
theorem ringKrullDim_lt_spanFinrank_of_adicCompletion_mul_eq_zero {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A]
    {a b : AdicCompletion (maximalIdeal A) A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) :
    ringKrullDim A < ((maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
  ringKrullDim_lt_spanFinrank_maximalIdeal fun _ =>
    not_isRegularLocalRing_of_mul_eq_zero ha hb hab inferInstance

end DartLean
