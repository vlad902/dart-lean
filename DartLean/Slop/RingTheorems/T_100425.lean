module

public import DartLean.Slop.Injectivity.InjectivityRules
public import DartLean.RingProperties.P_10.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100425` — reduced Baer rings of finite right uniform dimension are right IN

**Citation:** none (no published source identified; own proof).  The statement is exactly the entry's.

Proof (`InjectivityRules.P_106_left_of_reduced_baer`, left-handed): finite uniform dimension
splits `1` into finitely many primitive idempotents, central since `R` is reduced; each block
`R e` has no zero divisors (Baer + primitive) and finite uniform dimension, so two nonzero left
ideals in it meet (Goldie/Lam: otherwise `v uⁿ` spans an infinite independent family); the IN
splitting is done block by block.  No product decomposition is formed. -/

variable {R : Type u} [Ring R]

/-- **T_100425**: reduced ∧ Baer ∧ finite right uniform dimension ⟹ right Ikeda–Nakayama. -/
@[dart_ring_theorem]
theorem T_100425 :
    P_10 R ∧ P_7 R ∧ P_85.right R → P_106.right R :=
  fun ⟨hc0, hc1, hc2⟩ => (show P_10 R → P_7 R → P_85.right R → P_106.right R from fun h10 h7 h85 => by
  have : IsReduced Rᵐᵒᵖ := P_10.symmetric h10
  exact InjectivityRules.P_106_left_of_reduced_baer (R := Rᵐᵒᵖ) (P_7.symmetric h7) h85) hc0 hc1 hc2

/-- The mirror of T_100425 (left side). -/
theorem T_100425_left : P_10 R → P_7 R → P_85.left R → P_106.left R := fun h10 h7 h85 => by
  have : IsReduced R := h10
  exact InjectivityRules.P_106_left_of_reduced_baer h7 h85

end DartLean
