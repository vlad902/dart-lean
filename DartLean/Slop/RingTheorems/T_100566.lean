module

public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100566` — left serial ∧ top simple ⟹ left Bezout

**Proof.**  Let `1 = ∑ eᵢ` with orthogonal idempotents and every `R eᵢ` uniserial
(`NoethSerial.exists_family_left`).  If some `eᵢ R eⱼ ⊄ J(R)` then `R eᵢ ≅ R eⱼ`
(`SerialHelpers.rel_of_not_mem_jacobson`: an entry `a ∉ J` generates `R eⱼ`, since a
non-generator of a uniserial cyclic module lies in every maximal left ideal).  If
`eᵢ R eⱼ ⊆ J(R)`, then in the simple ring `R ⧸ J(R)` the two-sided ideal
`{z | ēᵢ R̄ z = 0}` contains `ēⱼ`, so `eᵢ = 0` or `eⱼ = 0`.  Hence all nonzero summands are
isomorphic, and the block criterion `SerialHelpers.isBezout_of_block` (row reduction over the
left chain corner, the elementwise form of "`Mₙ` of a left chain ring is left Bezout") gives left
Bezout.

**Citation:** none (`citation: []`).  No published statement of this rule is known; Warfield's
(*Bezout rings and serial rings*, Comm. Algebra 7 (1979) 533–545) Lemma 1 (`Mₙ` of a Bezout ring is Bezout) is the
matrix step only. -/

variable {R : Type u} [Ring R]

/-- **T_100566** (DaRT side codes `2 ∧ 0 ⟹ 2`): *left serial ∧ top simple ⟹ left Bezout.* -/
@[dart_ring_theorem]
theorem T_100566 : P_77.left R ∧ P_29 R → P_67.left R := fun ⟨h77, h29⟩ =>
  SerialHelpers.isBezout_of_P_77_left_of_P_29 h77 h29

/-- Mirror of `T_100566`: *right serial ∧ top simple ⟹ right Bezout.* -/
theorem T_100566_right : P_77.right R ∧ P_29 R → P_67.right R := fun ⟨h77, h29⟩ =>
  T_100566 (R := Rᵐᵒᵖ) ⟨h77, (SymmetricRingProperty.symmetric_iff' R P_29).mp h29⟩

end DartLean
