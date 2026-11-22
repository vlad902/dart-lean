module

public import DartLean.Slop.Socle.TopSimpleSocleHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100769` — top simple ∧ left McCoy ⟹ strongly connected

**Proof.**  Let `R ⧸ J(R)` be simple and `e ≠ 0, 1` idempotent.  `e ∉ J(R)` (idempotents in the
radical vanish), so `ē ≠ 0` generates the simple ring `R ⧸ J(R)`: lifting `1 = ∑ s̄ᵢ ē t̄ᵢ` gives
`∑ sᵢ e tᵢ ∈ 1 + J(R)`, a unit, so `R e R = R` (`exists_sum_mul_mul_eq_one_of_P_29`).  A ring with
a nontrivial full idempotent is not McCoy: Camillo–Nielsen, *McCoy rings and zero-divisors*,
J. Pure Appl. Algebra 212 (2008) 599–615, Theorem 10.1 (`not_P_156_left_of_full`, the PEIRCE pair
`f = (1-e) - M`, `g = e + M`, `M = ∑ (1-e) sᵢ e Xⁱ⁺¹`).  This extends `LOG_569` (simple ∧ ¬strongly
connected ⟹ ¬McCoy, Camillo–Nielsen Cor. 10.3) from simple to top simple rings; central
idempotents are covered too, so the conclusion is strongly connected rather than Abelian.
-/

variable {R : Type u} [Ring R]

/-- **T_100769** (matching `T_100769/LOG.yaml`, side codes `0 ∧ 2 ⟹ 0`): *top simple ∧ left McCoy ⟹
strongly connected*. -/
@[dart_ring_theorem]
theorem T_100769 : P_29 R ∧ P_156.left R → P_37 R :=
  fun ⟨h29, h156⟩ => P_37_of_P_29_of_P_156_left h29 h156

/-- **T_100769, mirror** (side codes `0 ∧ 3 ⟹ 0`). -/
theorem T_100769_mirror : P_29 R ∧ P_156.right R → P_37 R :=
  fun ⟨h29, h156⟩ => (P_37.symmetric_iff R).mpr
    (P_37_of_P_29_of_P_156_left (R := Rᵐᵒᵖ) ((P_29.symmetric_iff R).mp h29) h156)

end DartLean
