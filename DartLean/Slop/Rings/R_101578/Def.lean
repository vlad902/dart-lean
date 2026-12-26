module

public import DartLean.Slop.Rings.R_101578.Monoid
public import DartLean.Slop.SkewMonoidField.UniversalField

@[expose] public section

/-! # R_101578: the skew monoid ring `F_∞ ∗ M_ord⁺`

This ring has no DaRT `RING` id.

* `M = Mord = S₀ ∪ {1}`: the countable closure of `∅` under the demands (M2), (M3), (C), (Tr) inside
  the tame order-embeddings of the rigid countable order `X`
  (`DartLean/Slop/Rings/R_101578/Monoid.lean`). It has no free parameter.
* `F_∞ = UniversalField M k(X)`: the union of an `ω₁`-chain of `M`-fields over the seed field
  `k(X)` (`M` acting by substitution of variables). The base field `k` is a free parameter (the
  informal record takes `k` countable; nothing below uses that).
* `R_101578 prm = F_∞ ∗ M = ⊕_{m ∈ M} F_∞ m` with `m a = (m • a) m`.
-/

namespace DartLean

namespace R_101578

open SkewMonoidField R_101578

/-- The coefficient field `F_∞ = UniversalField M_ord⁺ k(X)`. -/
abbrev Finf (k : Type) [Field k] : Type :=
  Universal.UniversalField Mord (Seed k X)

end R_101578

open SkewMonoidField R_101578 R_101578

/-- The parameters of `R_101578`: the base field `k`. -/
structure R_101578.Param where
  k : Type
  [field : Field k]

attribute [instance] R_101578.Param.field

/-- Vacuity guard: the family is nonempty. -/
instance R_101578.Param.nonempty : Nonempty R_101578.Param := ⟨⟨ℚ⟩⟩

/-- **R_101578**: the skew monoid ring `F_∞ ∗ M_ord⁺`, for a base
field `k`. -/
@[implicit_reducible]
def R_101578 (prm : R_101578.Param) : Type :=
  SkewMonoidAlgebra (Finf prm.k) Mord

variable (prm : R_101578.Param)

noncomputable instance : Ring (R_101578 prm) :=
  inferInstanceAs (Ring (SkewMonoidAlgebra (Finf prm.k) Mord))

instance : Nontrivial (R_101578 prm) :=
  inferInstanceAs (Nontrivial (SkewMonoidAlgebra (Finf prm.k) Mord))

end DartLean
