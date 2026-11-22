module

public import DartLean.Slop.PI.CauchonFBN

@[expose] public section

universe u

namespace DartLean

/-! # `T_101171` — Noetherian (left) ∧ PI ⟹ ACC on annihilators (right)

**Citation.** Cauchon's theorem (G. Cauchon, thèse, Orsay 1976, Théorème II 7) as K. R. Goodearl,
R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*, 2nd ed. (2004),
Proposition 9.9 (right FBN ⟹ DCC on right annihilators of subsets of every f.g. right module; used
in the mirror with the module `R`), together with J. C. McConnell, J. C. Robson, *Noncommutative
Noetherian Rings* (2001), 13.6.6 (every PI ring is fully bounded).

**Proof** (`DartLean/Slop/PI/CauchonFBN.lean`).  A left Noetherian PI ring `R` is left bounded modulo
primes: an essential left ideal of the prime left Noetherian PI ring `R ⧸ P` contains a regular
`c` (Goldie), `c` satisfies a nontrivial central relation (Formanek's central coordinates), and
the lowest nonzero coefficient is a nonzero central element of `R c`
(`CauchonFBN.leftBoundedPrimes_of_P_51`).  Cauchon's argument, run relative to a submodule by
Noetherian induction and with Goldie rank replaced by an ascending chain of left ideals, gives DCC
on left annihilators (`CauchonFBN.stableMod_of_leftBoundedPrimes`), i.e. ACC on right annihilators
(`CauchonFBN.P_89_right_of_stableMod`).
-/

variable {R : Type u} [Ring R]

/-- **T_101171** (matching `T_101171/LOG.yaml`, side codes `2:64 ∧ 0:51 ⟹ 3:89`):
*left Noetherian ∧ PI ⟹ ACC on right annihilators.* -/
@[dart_ring_theorem]
theorem T_101171 : P_64.left R ∧ P_51 R → P_89.right R := fun ⟨h64, h51⟩ =>
  CauchonFBN.P_89_right_of_P_64_left_of_P_51 h64 h51

/-- The mirror of `T_101171`: *right Noetherian ∧ PI ⟹ ACC on left annihilators.* -/
theorem T_101171_left : P_64.right R ∧ P_51 R → P_89.left R := fun ⟨h64, h51⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_101171 (R := Rᵐᵒᵖ) ⟨h64, P_51.symmetric h51⟩)

end DartLean
