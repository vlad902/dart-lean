module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_241
public import DartLean.Slop.RingTheorems.T_417

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000264` (no citation recorded upstream): *"ring is Noetherian on the right AND ring
is principally injective on the right `===>` ring is Artinian on the left and right."*

Raw DART: `hyps = ring_deduced("has",3,64) AND ring_deduced("has",3,95)`,
`concs = ring_deduced("has",1,63)`. Side `3` on both hypotheses is this repo's `.right`
(`P_64.right`, `P_95.right`); side `1` on the conclusion is two-sided, i.e. `P_63.left R ∧
P_63.right R`.

**Chain**, composing four already-proved theorems:

1. `T_10` (`LOG_000010`, right Noetherian ⟹ right Goldie), read at `Rᵐᵒᵖ`, turns `P_64.right R`
   into `P_86.right R`.
2. `T_116` (`LOG_000116`, right Goldie `↔` ACC right-annihilators ∧ finite right uniform
   dimension) projects `P_86.right R` onto `P_89.right R` (ACC on right annihilators).
3. `T_417` (`LOG_000417`, Rutter: ACC right-annihilators + right P-injective ⟹ left Artinian)
   consumes `P_89.right R` and the hypothesis `P_95.right R` to give `P_63.left R`.
4. `T_241` (`LOG_000241`, left Artinian `↔` π-regular ∧ left Noetherian) is used twice: its `mp`
   direction extracts `P_46 R` (π-regular, symmetric) from the `P_63.left R` just obtained; its
   `mpr` direction, read at `Rᵐᵒᵖ`, then recombines that same `P_46` fact (transported to `Rᵐᵒᵖ` via
   `SymmetricRingProperty.symmetric_iff`, since π-regularity is two-sided) with the *given*
   `P_64.right R` (= `P_64.left Rᵐᵒᵖ`) to produce `P_63.right R`.

So both sides of `P_63` are obtained, one via Rutter's theorem and one via the
Fitting-lemma/Hopkins–Levitzki characterization of Artinian rings (`T_241`) applied at the
opposite ring, no `Rᵐᵒᵖ`-hypothesis needed beyond what the given right-Noetherian hypothesis
already supplies. -/
@[dart_ring_theorem]
theorem T_264 : P_64.right R ∧ P_95.right R → P_63.left R ∧ P_63.right R := by
  rintro ⟨hnoeth, hpi⟩
  have h86 : P_86.right R := T_10 (R := Rᵐᵒᵖ) hnoeth
  have h89 : P_89.right R := ((T_116 (R := R)).mp h86).1
  have hleft : P_63.left R := T_417 ⟨h89, hpi⟩
  obtain ⟨hreg, _⟩ := T_241_mp hleft
  have hregOp : P_46 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P_46 |>.mp hreg
  have hright : P_63.right R := T_241_mpr (R := Rᵐᵒᵖ) ⟨hregOp, hnoeth⟩
  exact ⟨hleft, hright⟩

end DartLean
