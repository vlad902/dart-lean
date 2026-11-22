module

public import DartLean.Slop.Radicals.AbelianPIRTwoPrimal
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100694` — Abelian ∧ principal ideal ring (left) ⟹ 2-primal

**Proof** (`AbelianPIR.P_34_of_P_40_of_isPrincipalIdealRing`, in `AbelianPIRTwoPrimal.lean`).
Let `N = P(R)` be the prime radical.  `R ⧸ N` is a semiprime principal left ideal ring, and it is
Abelian: idempotents lift modulo the nil ideal `N` to idempotents of `R`, which are central.  A
semiprime Abelian principal left ideal ring is reduced: for `x² = 0` write `l(x) ⊕ C = S c`
(essential, `C` a complement); Goldie's theorem makes `c` regular, `{r | r c ∈ l(x)}` is then a
direct summand `S e` with `e` a (central) idempotent, and `e x = 0`, `x = x e` give `x = 0`.  So
every nilpotent of `R` lies in `N`, the nilpotents form the ideal `N`, and `R` is 2-primal.

**Citation.**  A. W. Goldie, *Non-commutative principal ideal rings*, Arch. Math. **13** (1962)
213–221, Theorems A and B (a semiprime principal right ideal ring is a finite direct sum of prime
ones, each a full matrix ring over a Noetherian domain; mirrored here to the left), which with
idempotent lifting gives the rule at once.  The formalization does not use the structure theorem:
it uses only Goldie's regular-element theorem (an essential left ideal of a semiprime left
Noetherian ring contains a regular element).
-/

/-- **T_100694**: an Abelian principal left ideal ring is 2-primal. -/
@[dart_ring_theorem]
theorem T_100694 {R : Type u} [Ring R] : P_40 R ∧ P_66.left R → P_34 R :=
  fun ⟨hab, hpir⟩ =>
    haveI : IsPrincipalIdealRing R := hpir
    AbelianPIR.P_34_of_P_40_of_isPrincipalIdealRing hab

/-- Mirror of **T_100694**: an Abelian principal right ideal ring is 2-primal. -/
theorem T_100694_right {R : Type u} [Ring R] : P_40 R ∧ P_66.right R → P_34 R :=
  fun ⟨hab, hpir⟩ => (SymmetricRingProperty.symmetric_iff R P_34).mpr
    (T_100694 (R := Rᵐᵒᵖ) ⟨P_40.symmetric hab, hpir⟩)

end DartLean
