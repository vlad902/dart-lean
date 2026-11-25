module

public import DartLean.Slop.ChainConditions.GoldiePIRStructure
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101369` — principal ideal ring (L) ∧ ACC principal (R) ∧ uniform (L) ∧ ¬prime ⟹ Artinian (L)

DaRT sides: `P_66` (principal ideal ring), `P_105` (uniform) and the conclusion `P_63`
(Artinian) are on the **left**, `P_88` (ACC on principal ideals) is on the **right**; `P_9`
(prime) is symmetric.

**Proof.**  This project's own argument (a citation search found no source; it follows the mirror
of Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13 (1962), §3, with right ACCP in
place of right Noetherian).  Left uniform makes any two nonzero two-sided ideals meet, so `0` is
meet-irreducible among two-sided ideals.  For a meet-irreducible two-sided ideal `Q` of a left
principal ideal ring with right ACCP, `R ⧸ Q` is prime or semiprimary
(`GoldiePIR.prime_or_isSemiprimaryRing`: Goldie's Lemma 3.4 gives "`BA = 0` ⟹ `B = 0` or `A`
nilpotent", the prime radical is then prime, and a proper prime above it forces a simple
Artinian top via the Krull intersection `PIRKrull.exists_mul_one_sub_eq_zero`).  A semiprimary
left Noetherian ring is left Artinian (Hopkins–Levitzki).
-/

variable {R : Type u} [Ring R]

/-- **T_101369** (DaRT sides): left principal ideal ring ∧ ACC on principal right ideals ∧ left
uniform ∧ not prime ⟹ left Artinian. -/
@[dart_ring_theorem]
theorem T_101369 : P_66.left R ∧ P_88.right R ∧ P_105.left R ∧ ¬ P_9 R → P_63.left R := by
  rintro ⟨h66, h88, h105, h9⟩
  have : IsPrincipalIdealRing R := h66
  exact GoldiePIR.isArtinianRing_of_uniform h88 h105 h9

/-- The mirror of `T_101369`: right principal ideal ring ∧ ACC on principal left ideals ∧ right
uniform ∧ not prime ⟹ right Artinian. -/
theorem T_101369_mirror : P_66.right R ∧ P_88.left R ∧ P_105.right R ∧ ¬ P_9 R → P_63.right R :=
  fun ⟨h66, h88, h105, h9⟩ => T_101369 (R := Rᵐᵒᵖ)
    ⟨h66, RingProperty.right_op_of_left R h88, h105,
      fun h => h9 ((SymmetricRingProperty.symmetric_iff' R P_9).2 h)⟩

end DartLean
