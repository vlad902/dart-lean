module

public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100781` — semiperfect ∧ left Bezout ∧ directly irreducible ⟹ top simple Artinian

**Generalization.**  The entry was proposed with "left principal ideal ring" (`2:66`,
`T_100781_pir`); only left Bezout is used.

**Extra hypothesis.**  `Nontrivial R` (DaRT's standing assumption): the zero ring is semiperfect,
Bezout and directly irreducible, but `0 ⧸ J` is not a simple ring.

**Citation.**  None; own proof.  It is a
one-sided relative of Asano's theorem (an Artinian principal ideal ring is a finite product of full
matrix rings over local rings), which needs two-sided Artinian PIR and so cannot be cited here.

**Proof** (`PIRBlocks.P_30_of_bezout`).
1. *Block condition* (`PIRBlocks.blockCond_of_isBezout`): for idempotents `e, f`, `f R e ⊆ J`
   forces `f R e = 0`.  For `x = f r e` the f.g. left ideal `R x + R (1 - e)` is principal,
   `= R t`; with `p = t e`, `q = t (1 - e)` a cancellation count in the semisimple ring `R ⧸ J`
   gives `p ∈ J p`, so `p = 0` and `x = 0`.
2. Let `1 = ∑ εᵢ` with orthogonal local idempotents and fix `ε i₀`.  If `εⱼ` has the type of
   `ε i₀` and `εₖ` does not, then `εⱼ R εₖ ⊆ J` and `εₖ R εⱼ ⊆ J`, hence both vanish by step 1.  So
   `E = ∑ {εⱼ | εⱼ of the type of ε i₀}` is a central idempotent, `E ≠ 0`, and direct
   irreducibility gives `E = 1`: all `εᵢ` have one type.
3. The isotypic component of that type in `R ⧸ J` contains `1`, so `R ⧸ J` is isotypic
   semisimple, i.e. simple Artinian (Wedderburn–Artin). -/

variable {R : Type u} [Ring R]

/-- **T_100781** (matching `T_100781/LOG.yaml`, side codes `0:25 ∧ 2:67 ∧ 0:38 ⟹ 0:30`): *a
nontrivial semiperfect, left Bezout, directly irreducible ring is top simple Artinian.* -/
@[dart_ring_theorem]
theorem T_100781 [Nontrivial R] : P_25 R ∧ P_67.left R ∧ P_38 R → P_30 R :=
  fun ⟨h25, h67, h38⟩ =>
    have : IsBezout R := h67
    PIRBlocks.P_30_of_bezout h25 h38

/-- **T_100781, mirror** (side codes `0:25 ∧ 3:67 ∧ 0:38 ⟹ 0:30`): `T_100781` at `Rᵐᵒᵖ`. -/
theorem T_100781_right [Nontrivial R] : P_25 R ∧ P_67.right R ∧ P_38 R → P_30 R :=
  fun ⟨h25, h67, h38⟩ => (P_30.symmetric_iff R).mpr
    (T_100781 (R := Rᵐᵒᵖ) ⟨(P_25.symmetric_iff R).mp h25, h67, (P_38.symmetric_iff R).mp h38⟩)

/-- **T_100781, as proposed** (`0:25 ∧ 2:66 ∧ 0:38 ⟹ 0:30`). -/
theorem T_100781_pir [Nontrivial R] : P_25 R ∧ P_66.left R ∧ P_38 R → P_30 R :=
  fun ⟨h25, h66, h38⟩ =>
    have : IsPrincipalIdealRing R := h66
    T_100781 ⟨h25, (inferInstance : IsBezout R), h38⟩

end DartLean
