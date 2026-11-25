module

public import DartLean.Slop.CSContinuous.GoldieCSSymmetry

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101166` — semiprime ∧ Goldie (right) ∧ CS (left) ⟹ CS (right) ∧ Goldie (left)

**Strengthening.** The informal rule concluded only right CS.  Step 1 also yields left Goldie
(`GoldieCS.P_86_right_of_goldie_of_cs` in the mirror form), added to the conclusion: the forward
reading of that conjunct is already derivable, but its contrapositive
(`¬Goldie (L) ∧ semiprime ∧ CS (L) ⟹ ¬Goldie (R)`) is new to the rule engine.

**Citation.** None: this is the project's own argument (probably folklore in the
Chatters–Hajarnavis circle of results on CS Goldie rings, but no locator is known).  The deep ingredient is Goldie's theorem (semisimple classical
quotient ring), already in this repo (`GoldieSemiprime.isSemisimpleRing_oreLocalization`, `T_254`).

**Proof** (mirror form `T_101166_left`, `DartLean/Slop/CSContinuous/GoldieCSSymmetry.lean`): `R` semiprime,
left Goldie, right CS.
1. `R` is left Ore with semisimple classical left quotient ring `Q`.  Right annihilators of `R`
   embed strictly monotonically into the right ideals of `Q` (`r(X) ↦ r(X)·Q`, read in `Qᵐᵒᵖ`), so
   they satisfy ACC and DCC.  An infinite independent family `f n` of right ideals would give, by
   right CS, summands `eₙ R ⊇ ⨁_{k≥n} f k` (essentially) with `eₙ R = r(l(⨁_{k≥n} f k))` (right
   nonsingularity), and DCC forces `f n ⊆ eₙ₊₁ R`, which meets `f n` trivially.  So `R` is right
   Goldie, hence right Ore and right nonsingular.
2. For a left ideal `I ≠ 0`: `Q I = Q e` with `e² = e`, and `I` is essential in `L = Q e ∩ R`.
   The right ideal `P = {b ∈ R | e b = 0}` is essential in a summand `g R` (right CS); `a := s·e g`
   (`s` a left denominator) kills an essential right ideal, so `e g = 0` and `P = g R`.  Using a
   right denominator `(1 - e) t = b ∈ P`, `L = {x | x g = 0} = R (1 - g)`, a summand.

**Hypotheses.** None beyond DaRT's. -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_101166**: semiprime ∧ left Goldie ∧ right CS ⟹ left CS ∧ right Goldie. -/
theorem T_101166_left : P_11 R ∧ P_86.left R ∧ P_110.right R → P_110.left R ∧ P_86.right R :=
  fun ⟨h11, h86, hcs⟩ => ⟨GoldieCS.P_110_left_of_goldie_of_cs h11 h86 hcs,
    GoldieCS.P_86_right_of_goldie_of_cs h11 h86 hcs⟩

/-- **`T_101166`**: `PROP_000011 ∧ PROP_000086 (right) ∧ PROP_000110 (left) ⟹
PROP_000110 (right) ∧ PROP_000086 (left)`. -/
@[dart_ring_theorem]
theorem T_101166 : P_11 R ∧ P_86.right R ∧ P_110.left R → P_110.right R ∧ P_86.left R :=
  fun ⟨h11, h86, hcs⟩ => by
    have h := T_101166_left (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_11).mp h11, h86,
      P_110.well_defined (RingEquiv.opOp R) hcs⟩
    exact ⟨h.1, P_86.well_defined (RingEquiv.opOp R).symm h.2⟩

end DartLean
