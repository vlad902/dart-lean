module

public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100567` — left serial ∧ Abelian ⟹ left Bezout

**Proof.**  Let `1 = ∑ eᵢ` with orthogonal idempotents and every `R eᵢ` uniserial
(`NoethSerial.exists_family_left`).  In an Abelian ring the `eᵢ` are central, so
`eᵢ r eⱼ = r eᵢ eⱼ = 0` for `i ≠ j` (`SerialHelpers.block_of_P_40`), and the block criterion
`SerialHelpers.isBezout_of_block` applies (here it reduces to: a f.g. left ideal `I` is
`∑ R aᵢ` with `R aᵢ = I eᵢ` cyclic in the uniserial `R eᵢ`, and `I = R (∑ aᵢ)`).  No
`Nontrivial` hypothesis is needed.

**Citation:** none (`citation: []`); same bounded search as `T_100566` (Puninski 2001,
Warfield 1979, Tuganbaev 1998, Facchini 1998). -/

variable {R : Type u} [Ring R]

/-- **T_100567** (DaRT side codes `2 ∧ 0 ⟹ 2`): *left serial ∧ Abelian ⟹ left Bezout.* -/
@[dart_ring_theorem]
theorem T_100567 : P_77.left R ∧ P_40 R → P_67.left R := fun ⟨h77, h40⟩ =>
  SerialHelpers.isBezout_of_P_77_left_of_P_40 h77 h40

/-- Mirror of `T_100567`: *right serial ∧ Abelian ⟹ right Bezout.* -/
theorem T_100567_right : P_77.right R ∧ P_40 R → P_67.right R := fun ⟨h77, h40⟩ =>
  T_100567 (R := Rᵐᵒᵖ) ⟨h77, (SymmetricRingProperty.symmetric_iff' R P_40).mp h40⟩

end DartLean
