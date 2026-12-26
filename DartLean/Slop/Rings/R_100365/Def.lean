module

public import DartLean.Slop.Rings.R_100365.Model
public import Mathlib.Algebra.Field.ULift

@[expose] public section

/-! # R_100365: Dubrovin's chain ring `T = S/tJ(S)`

N. I. Dubrovin, *On chain rings*, Uspekhi Mat. Nauk 37:4 (1982) 139–140, closing example (also
cited in R. Mazurek, *Remarks on zero-divisors in chain rings*, Arch. Math. 52 (1989) 428–432).
This ring has no DaRT `RING` id.

**The construction.** `N = ⊕_{i ∈ ℤ} ℤ eᵢ` is ordered lexicographically with the smallest index
dominant, `G = N ⋊ ⟨t⟩` with `t eᵢ t⁻¹ = eᵢ₋₁` and the `t`-exponent dominant, and
`H = {g ∈ N : gᵢ = 0 for i < 0}` is a convex subgroup with `t⁻¹ H t ⊊ H`. In the Malcev–Neumann
division ring `K((G))`, `S = {d : v(d) ≥ h for some h ∈ H}` is a chain domain with maximal ideal
`J = {d : v(d) > H}`, `tJ` is an ideal, and `T = S/tJ`.

**How it is formalized.** Splitting a series by its `t`-exponent, `K((G)) = F((t; σ))` with
`F = K((N))` commutative, `S = S₀ + t F⟦t; σ⟧` and `tJ = t J₀ + t² F⟦t; σ⟧`, where `S₀ ⊆ F` is the
valuation ring of the coarsening of the `N`-valuation by `H` and `J₀` its maximal ideal. Hence
`T = S₀ ⊕ t·(F/J₀)` with `(s + t m)(s' + t m') = s s' + t (τ(s) m' + m s')`, `τ(s) = t⁻¹ s t`:
the trivial extension of `S₀` by `F/J₀` with the left action twisted by `τ`. We define `T` as this
trivial extension, so no noncommutative series ring is needed. Concretely
`R_100365 prm = (R_100365.Data.A (R_100365.data prm.K))ᵐᵒᵖ`, where `Data.A = S₀ ⋉ (F/J₀)` carries the natural
left action and the `τ`-twisted right action (`DartLean/Slop/Rings/R_100365/DubrovinChain/Basic.lean`); the
opposite is taken because the repo's module theory is left-handed, and Dubrovin's right
`T`-modules are left `Data.A`-modules.

The base field `K` is a free parameter.
-/

namespace DartLean

universe u

/-- The parameters of `R_100365`: the base field `K`. -/
structure R_100365.Param where
  K : Type u
  [field : Field K]

attribute [instance] R_100365.Param.field

/-- Vacuity guard: the family is nonempty. -/
instance R_100365.Param.nonempty : Nonempty R_100365.Param.{u} := ⟨⟨ULift.{u} ℚ⟩⟩

/-- **R_100365**: Dubrovin's chain ring `T = S/tJ(S)` over a field `K`, realised as
`(S₀ ⋉ (K((N))/J₀))ᵐᵒᵖ`. -/
@[implicit_reducible]
def R_100365 (prm : R_100365.Param.{u}) : Type u := (R_100365.Data.A (R_100365.data prm.K))ᵐᵒᵖ

variable (prm : R_100365.Param.{u})

noncomputable instance : Ring (R_100365 prm) :=
  inferInstanceAs (Ring (R_100365.Data.A (R_100365.data prm.K))ᵐᵒᵖ)

instance : Nontrivial (R_100365 prm) :=
  inferInstanceAs (Nontrivial (R_100365.Data.A (R_100365.data prm.K))ᵐᵒᵖ)

end DartLean
