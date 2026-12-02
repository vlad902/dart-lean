module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Divisibility.LeftPIRCS

@[expose] public section

universe u

namespace DartLean

/-! # `T_101215` — left principal ideal ring ∧ right CS ⟹ right Bezout

**Proof** (engine: `DartLean/Slop/Divisibility/LeftPIRCS.lean`, `LeftPIRCS.concl`).  By Johnson's decomposition
(A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123, Springer 1970, II.4.1–4.2;
`PIRSocleFactor.exists_primary_decomposition`) `R` is a finite product of left PIRs `B` with a
nilpotent two-sided `W` and `B ⧸ W` prime; right CS passes to each factor
(`PIRPrimaryQF.isCSRing_of_pi`) and the conclusion passes back to the product (`MP_5`).
* `W = 0`: `B` is a prime left Goldie ring.
* `W ≠ 0`: `B` is left Artinian (`LeftPIRCS.isArtinianRing_of_primary_of_cs`).  Right CS and left
  Noetherian give finite right uniform dimension; for `W² ≠ 0` this is the `PIRPrimaryOre` engine
  (`PIRPrimaryOre.isArtinianRing_of_sq_ne_bot`).  For `W² = 0`: an element `c` regular modulo `W`
  with `c W = 0` is impossible (the CS closure `f B` of `W` and `g = 1 - f` make left
  multiplication by `g c` injective on `B ⧸ W`, so `g` generates an essential right ideal of
  `B ⧸ W` and `f ∈ W`); hence `ℓ(W) ⊆ W`, left multiplication by such `c` is injective on `W`, the
  rank trick gives `ℓ(w) ⊆ W` for `W = B w`, and every regular element of `B ⧸ W` is a unit.  So
  `B` is left Artinian and, being right CS, quasi-Frobenius (`PIRPrimaryQF.P_19_of_isCSRing_op`).

Right Bezout: prime factors are right Goldie (`GoldieCS.P_86_right_of_goldie_of_cs`), and right
Goldie + semiprime + left Bezout gives right Bezout (`GoldieBezout.isBezout_of_isBezout_op` on
`Rᵐᵒᵖ`); the quasi-Frobenius factors are right serial with simple `B ⧸ J`, hence right principal
ideal rings (`PIRSerial.P_77_left_of_dual`, `PrimarySerialPIR`).

The classical route goes through Goldie's structure theorem, Morita theory
and matrix units; the formalization replaces those by uniform dimension and the rank trick.
Citation: none found.  DaRT's publications were searched (Jategaonkar, CS / extending rings,
principal ideal rings) and Jategaonkar's LNM 123 contains the structure theory used but not this
statement; the rule is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101215** (matching `T_101215/LOG.yaml`, side codes `2:66 ∧ 3:110 ⟹ 3:67`): *a left
principal ideal ring that is right CS is right Bezout.* -/
@[dart_ring_theorem]
theorem T_101215 : P_66.left R ∧ P_110.right R → P_67.right R := by
  rintro ⟨h66, h110⟩
  have : IsPrincipalIdealRing R := h66
  exact (LeftPIRCS.concl (isCSRing_of_P_110 (R := Rᵐᵒᵖ) h110)).2.1

/-- **T_101215, mirror** (side codes `3:66 ∧ 2:110 ⟹ 2:67`): `T_101215` at `Rᵐᵒᵖ`. -/
theorem T_101215_mirror : P_66.right R ∧ P_110.left R → P_67.left R := fun ⟨h66, h110⟩ ↦
  (RingProperty.left_iff_right_op R).mpr
    (T_101215 (R := Rᵐᵒᵖ) ⟨h66, (RingProperty.left_iff_right_op R).mp h110⟩)

end DartLean
