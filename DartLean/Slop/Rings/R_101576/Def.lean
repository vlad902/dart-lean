module

public import DartLean.Slop.Rings.R_101576.Monoid
public import DartLean.Slop.SkewMonoidField.UniversalField

@[expose] public section

/-! # R_101576: the skew monoid ring `F_∞ ∗ M_free`

This ring has no DaRT `RING` id.

* `M = Mfree p = S₀ ∪ {1}`: the countable demand closure of a countable seed `Σ ⊆ S₀^big` of
  injective, non-surjective self-maps of `X = ℕ × ℕ` (`DartLean/Slop/Rings/R_101576/Monoid.lean`).
  The seed `Σ` is the parameter `R_101576.Param`; the seed
  `x₀, y₀, x₀β_i⁻¹` is one member of the family, and every fact here holds for every seed.
* `F_∞ = UniversalField M k(X)`: the union of an `ω₁`-chain of `M`-fields over the seed field
  `k(X)` (`M` acting by substitution of variables). The base field `k` is a free parameter.
* `R_101576 p k = F_∞ ∗ M = ⊕_{m ∈ M} F_∞ m` with `m a = (m • a) m`.
-/

namespace DartLean

namespace R_101576

open SkewMonoidField

/-- Vacuity guard: the family is nonempty (the empty seed is admissible). -/
instance Param.nonempty : Nonempty Param :=
  ⟨⟨∅, Set.countable_empty, Set.empty_subset _⟩⟩

/-- The coefficient field `F_∞ = UniversalField M_free k(X)`. -/
abbrev Finf (p : Param) (k : Type) [Field k] : Type :=
  Universal.UniversalField (Mfree p) (Seed k X)

end R_101576

open SkewMonoidField R_101576

/-- **R_101576**: the skew monoid ring `F_∞ ∗ M_free`, for a seed `p` and a
base field `k`. -/
@[implicit_reducible]
def R_101576 (p : R_101576.Param) (k : Type) [Field k] : Type :=
  SkewMonoidAlgebra (Finf p k) (Mfree p)

variable (p : R_101576.Param) (k : Type) [Field k]

noncomputable instance : Ring (R_101576 p k) :=
  inferInstanceAs (Ring (SkewMonoidAlgebra (Finf p k) (Mfree p)))

instance : Nontrivial (R_101576 p k) :=
  inferInstanceAs (Nontrivial (SkewMonoidAlgebra (Finf p k) (Mfree p)))

end DartLean
