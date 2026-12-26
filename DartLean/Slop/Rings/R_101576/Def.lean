module

public import DartLean.Slop.Rings.R_101576.Monoid
public import DartLean.Slop.SkewMonoidField.UniversalField

@[expose] public section

/-! # R_101576: the skew monoid ring `F_∞ ∗ M_free`

This ring has no DaRT `RING` id.

* `M = Mfree p = S₀ ∪ {1}`: the countable demand closure of a countable seed `Σ ⊆ S₀^big` of
  injective, non-surjective self-maps of `X = ℕ × ℕ` (`DartLean/Slop/Rings/R_101576/Monoid.lean`).
  The seed `Σ` is a parameter (`R_101576.SeedParam`); the seed
  `x₀, y₀, x₀β_i⁻¹` is one member of the family, and every fact here holds for every seed.
* `F_∞ = UniversalField M k(X)`: the union of an `ω₁`-chain of `M`-fields over the seed field
  `k(X)` (`M` acting by substitution of variables). The base field `k` is a free parameter.
* `R_101576 prm = F_∞ ∗ M = ⊕_{m ∈ M} F_∞ m` with `m a = (m • a) m`.
-/

namespace DartLean

namespace R_101576

open SkewMonoidField

/-- There is an admissible seed (the empty seed is admissible). -/
instance SeedParam.nonempty : Nonempty SeedParam :=
  ⟨⟨∅, Set.countable_empty, Set.empty_subset _⟩⟩

/-- The coefficient field `F_∞ = UniversalField M_free k(X)`. -/
abbrev Finf (p : SeedParam) (k : Type) [Field k] : Type :=
  Universal.UniversalField (Mfree p) (Seed k X)

end R_101576

open SkewMonoidField R_101576

/-- The parameters of `R_101576`: the seed `Σ` and the base field `k`. -/
structure R_101576.Param where
  seedParam : R_101576.SeedParam
  k : Type
  [field : Field k]

attribute [instance] R_101576.Param.field

/-- Vacuity guard: the family is nonempty. -/
instance R_101576.Param.nonempty : Nonempty R_101576.Param :=
  ⟨⟨Classical.arbitrary _, ℚ⟩⟩

/-- **R_101576**: the skew monoid ring `F_∞ ∗ M_free`, for a seed
`prm.seedParam` and a base field `prm.k`. -/
@[implicit_reducible]
def R_101576 (prm : R_101576.Param) : Type :=
  SkewMonoidAlgebra (Finf prm.seedParam prm.k) (Mfree prm.seedParam)

variable (prm : R_101576.Param)

noncomputable instance : Ring (R_101576 prm) :=
  inferInstanceAs (Ring (SkewMonoidAlgebra (Finf prm.seedParam prm.k) (Mfree prm.seedParam)))

instance : Nontrivial (R_101576 prm) :=
  inferInstanceAs (Nontrivial (SkewMonoidAlgebra (Finf prm.seedParam prm.k) (Mfree prm.seedParam)))

end DartLean
