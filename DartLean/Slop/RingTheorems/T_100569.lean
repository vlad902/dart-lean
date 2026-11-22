module

public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100569` — left serial ∧ left ACCP ⟹ left Noetherian

**Proof.**  Write `R = ∑ fᵢ` with every `fᵢ` a uniserial left ideal.  For `N ≤ fᵢ`, ACCP gives a
maximal principal left ideal `R x ≤ N`; every `R y ≤ N` is comparable with `R x`, hence below
it, so `N = R x` (`SerialHelpers.isPrincipal_of_le_of_chain_of_accp`).  So each summand is a
Noetherian module, `1` lies in finitely many of them, and `R` is left Noetherian.  This is the
ACCP analogue of `T_100364` (semi-Noetherian); the independence of the summands is not used.

**Citation:** none (`citation: []`).  A bounded search (Puninski, *Serial Rings*, 2001;
Facchini, *Module Theory*, 1998, which uses the chain-ring case "a chain ring with ACC on
principal right ideals is right Noetherian" in the proof of Thm. 10.18; Warfield 1979) found no
statement for one-sided serial rings. -/

variable {R : Type u} [Ring R]

/-- **T_100569** (DaRT side codes `2 ∧ 2 ⟹ 2`): *left serial ∧ left ACCP ⟹ left Noetherian.* -/
@[dart_ring_theorem]
theorem T_100569 : P_77.left R ∧ P_88.left R → P_64.left R := fun ⟨h77, h88⟩ =>
  SerialHelpers.isNoetherianRing_of_P_77_left_of_P_88_left h77 h88

/-- Mirror of `T_100569`: *right serial ∧ right ACCP ⟹ right Noetherian.* -/
theorem T_100569_right : P_77.right R ∧ P_88.right R → P_64.right R :=
  T_100569 (R := Rᵐᵒᵖ)

end DartLean
