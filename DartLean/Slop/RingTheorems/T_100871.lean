module

public import DartLean.Slop.Distributive.SerialPInjectiveHelpers
public import DartLean.Slop.RingTheorems.T_475

@[expose] public section

universe u

namespace DartLean

/-! # `T_100871` — left serial ∧ left P-injective ⟹ right serial

**Citation.**  None: this project's own proof.  A search of the held P-injective, dual-ring and
serial-ring texts (Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), and their 1995/1997/1999 papers
on P-injective, mininjective and dual rings) found no such statement.

**Generalization over the entry.**  The entry (T_100871) is *left serial ∧ right dual ⟹ right serial*
(`2:77 ∧ 3:91 ⟹ 3:77`, kept as `T_100871_entry`).  Only the left P-injectivity of a right dual
ring is used (`T_475_mirror`), so the hypothesis is weakened to left P-injective (`P_95`).

**Proof.**  Write `1 = Σ cᵢ` with orthogonal idempotents and every `R cᵢ` uniserial.  For
`a = cᵢ x`, `b = cᵢ y` and any `z`, `z a = 0 ⟺ (z cᵢ) a = 0`, so `l(a)` and `l(b)` are comparable
because `l(a) ∩ R cᵢ` and `l(b) ∩ R cᵢ` are (uniseriality of `R cᵢ`).  P-injectivity says
`l(a) ⊆ l(b) ⟹ b ∈ aR`, so `aR` and `bR` are comparable: `cᵢ R` is uniserial, and
`R = ⊕ cᵢ R` (`SerialPInj.P_77_right_of_P_77_left_of_P_95_left`). -/

variable {R : Type u} [Ring R]

/-- **T_100871, generalized** (`2:77 ∧ 2:95 ⟹ 3:77`): *left serial ∧ left P-injective ⟹ right
serial.* -/
@[dart_ring_theorem]
theorem T_100871 : P_77.left R ∧ P_95.left R → P_77.right R :=
  fun ⟨h77, h95⟩ => SerialPInj.P_77_right_of_P_77_left_of_P_95_left h77 h95

/-- The mirror of `T_100871`: *right serial ∧ right P-injective ⟹ left serial.* -/
theorem T_100871_right : P_77.right R ∧ P_95.right R → P_77.left R := fun ⟨h77, h95⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_100871 (R := Rᵐᵒᵖ) ⟨h77, h95⟩)

/-- **T_100871** as stated (`2:77 ∧ 3:91 ⟹ 3:77`): *left serial ∧ right dual ⟹ right serial.* -/
theorem T_100871_entry : P_77.left R ∧ P_91.right R → P_77.right R :=
  fun ⟨h77, h91⟩ => T_100871 ⟨h77, T_475_mirror h91⟩

end DartLean
