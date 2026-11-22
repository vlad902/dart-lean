module

public import DartLean.Slop.PI.PIRules
public import DartLean.Slop.RingTheorems.T_100046
public import DartLean.Slop.RingTheorems.T_100188
public import DartLean.Slop.RingTheorems.T_254

@[expose] public section

universe u

namespace DartLean

/-! # `T_100432` — semiprime PI + ACC on annihilators (either side) ⟹ Goldie and Ore, both sides

**Citation** (`T_100432/CITE.yaml`): L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure
and Applied Mathematics 84, Academic Press, New York, 1980, Theorem 1.7.34 (iii) ⟹ (ii), (v), via
Proposition 1.7.33: a semiprime PI ring with ACC on annihilator ideals has finitely many prime
ideals with intersection `0`, and its central localization is semisimple.

**Proof used here** (no central localization, no central polynomials):
1. ACC on left (or, via `Ann_l A = Ann_r A` for ideals in a semiprime ring, Rowen Remark 1.7.32,
   on right) annihilators gives ACC on annihilator ideals (`PIRules.accAnn_of_P_89_left/right`),
   and this condition is left–right symmetric (`PIRules.accAnn_op`).
2. Rowen Prop. 1.7.33 in the form: the annihilator `ann A` of a minimal nonzero annihilator ideal
   `A` is prime, and finitely many of them meet in `0` (`PIRules.exists_finset_primes`).
3. `R ↪ ∏ R ⧸ Pᵢ` as left modules; each `R ⧸ Pᵢ` is a prime PI ring, of finite left uniform
   dimension by Posner's argument (`P51.P_85_left_of_P_9_of_P_51`); hence `R` has finite left
   uniform dimension (`PIRules.P_85_left_of_accAnn`), and by symmetry finite right uniform
   dimension.
4. Semiprime PI ⟹ nonsingular (`T_100188`); finite uniform dimension + nonsingular ⟹ Goldie
   (`T_100046`); semiprime Goldie ⟹ Ore (`T_254`, Goldie's theorem).

**Statement vs. entry.**  Same as the entry.  The proof only uses ACC on two-sided annihilator
ideals (`PIRules.AccAnn`), which DaRT cannot express; `PIRules.P_85_left_of_accAnn` records that
form.
-/

variable {R : Type u} [Ring R]

/-- Semiprime PI + ACC on annihilator ideals ⟹ Goldie and Ore on both sides. -/
theorem goldie_ore_of_accAnn (h51 : P_51 R) (h11 : P_11 R) (hacc : PIRules.AccAnn R) :
    (P_86.left R ∧ P_86.right R) ∧ (P_94.left R ∧ P_94.right R) := by
  have hl : P_85.left R := PIRules.P_85_left_of_accAnn h11 h51 hacc
  have hr : P_85.right R := PIRules.P_85_left_of_accAnn (R := Rᵐᵒᵖ) (P_11.symmetric h11)
    (P_51.symmetric h51) (PIRules.accAnn_op h11 hacc)
  have g86l : P_86.left R := T_100046_mirror ⟨hl, T_100188 ⟨h11, h51⟩⟩
  have g86r : P_86.right R := T_100046 ⟨hr, T_100188_right h11 h51⟩
  exact ⟨⟨g86l, g86r⟩, T_254 ⟨g86l, h11⟩, T_254 (R := Rᵐᵒᵖ) ⟨g86r, P_11.symmetric h11⟩⟩

/-- **T_100432** (Rowen 1980, Thm 1.7.34): a semiprime PI ring with ACC on left or on right
annihilators is Goldie and Ore on both sides. -/
@[dart_ring_theorem]
theorem T_100432 :
    P_51 R ∧ P_11 R ∧ (P_89.left R ∨ P_89.right R) → (P_86.left R ∧ P_86.right R) ∧ (P_94.left R ∧ P_94.right R) :=
  fun ⟨h51, h11, h89⟩ => goldie_ore_of_accAnn h51 h11
    (h89.elim PIRules.accAnn_of_P_89_left (PIRules.accAnn_of_P_89_right h11))

end DartLean
