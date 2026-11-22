module

public import DartLean.Slop.Injectivity.FIInjectiveSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100628` — a semilocal FI-injective ring has finite uniform dimension (same side)

**No citation.**  The argument is original to this project; a search of Nicholson–Yousif,
*Quasi-Frobenius Rings* (CUP 2003) and of the held papers found no prior statement.  Left-handed
form (`FISemilocal.p85_left`): if `R x₀ ⊕ R x₁ ⊕ …` is an infinite direct sum of nonzero left
ideals, FI-injectivity applied to the projection `(⨁_{m ≠ n} R xₘ) ⊕ R xₙ → R xₙ` (cyclic image)
gives `gₙ` with `xₘ gₙ = 0` for `m ≠ n` and `xₙ gₙ = xₙ`.  The right ideals
`Aₙ = {r | xᵢ r ∈ xᵢ J for all i < n}` contain `J` and strictly decrease (`gₙ ∈ Aₙ ∖ Aₙ₊₁` by
Nakayama), contradicting the right Artinianity of the semisimple ring `R ⧸ J`.  (Equivalently:
`R ↠ ⨁ᵢ₌₀ⁿ xᵢ R` is onto, so `n` is bounded by the length of `R ⧸ J`.) -/

variable {R : Type u} [Ring R]

/-- **T_100628, left-handed mirror** (side codes `0:24 ∧ 2:108 ⟹ 2:85`). -/
theorem T_100628_left : P_24 R ∧ P_108.left R → P_85.left R := fun ⟨h24, h108⟩ =>
  FISemilocal.p85_left h24 h108

/-- **T_100628** (side codes `0:24 ∧ 3:108 ⟹ 3:85`): *semilocal ∧ right FI-injective ⟹ finite right
uniform dimension*. -/
@[dart_ring_theorem]
theorem T_100628 : P_24 R ∧ P_108.right R → P_85.right R := fun ⟨h24, h108⟩ =>
  FISemilocal.p85_left (R := Rᵐᵒᵖ) (P_24.symmetric h24) h108

end DartLean
