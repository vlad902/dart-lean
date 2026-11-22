module

public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100782` — left principal ideal ring ∧ right continuous ⟹ Frobenius

**Citation.**  None; own proof.

**Tightness.**  Right continuous cannot be weakened to right CS (`ℤ`), and left PIR cannot be
weakened to left Noetherian: the opposite of Björk's ring `F[t;σ] ⧸ (t²)`, `[F : σF] = 2`, is right
continuous and two-sided Artinian but not quasi-Frobenius.

**Proof** (`PIRBlocks`, section `Continuous`/`Frobenius`).  `R_R` is CS and C2.
1. *Semiperfect.*  Right CS + right C2 make `R` semiregular (Utumi); `R ⧸ J` is von Neumann regular
   and left Noetherian, hence semisimple.
2. *`J` nilpotent.*  `J = R a` and `a R ⊆ R a`, so the right annihilators `r(aᵏ)` are two-sided
   ideals and stabilise (left Noetherian); `r(a)` is an essential right ideal (Utumi:
   `J ⊆ Z(R_R)`), so `aⁿ = 0`, and `Jⁿ ⊆ R aⁿ = 0`.  So `R` is left Artinian (Hopkins–Levitzki),
   left serial (`T_100836`) with the block condition, and every local `R e` is uniserial.
3. *`l(J) = r(J)`.*  `⊆`: Utumi's `soc(R_R) · J = 0` on `Rᵐᵒᵖ`.  `⊇`: every local column `R e`
   contains `0 ≠ y` with `y J = 0` (`PIRBlocks.exists_mul_jacobson_eq_zero`), and in the uniserial
   `R e` an element `z` with `J z = 0` lies in every nonzero `R a ⊆ R e`
   (`PIRBlocks.exists_mul_eq_of_lchain`), in particular in `R y`.
4. *Quasi-Frobenius.*  Dieudonné's elementwise condition holds on the left (right uniformity of
   `e R` from right CS, plus `r(J) ⊆ l(J)`) and on the right (uniseriality of `R e`, plus
   `l(J) ⊆ r(J)`).  The annihilator-cover engine gives right Artinian, and Dieudonné's criterion
   gives QF (`PIRSerial.P_19_of_eqCond`).
5. *Frobenius.*  `soc(_R R) = R s` (left PIR) and `r̄ ↦ r s` maps `R ⧸ J` onto it; `R ⧸ J` has
   length `≤ n` (`n` local idempotents in a complete family) while the socle contains the `n`
   independent minimal left ideals `R yᵢ ⊆ R cᵢ`, so the map is an isomorphism. -/

variable {R : Type u} [Ring R]

/-- **T_100782** (matching `T_100782/LOG.yaml`, side codes `2:66 ∧ 3:92 ⟹ 0:18`): *a left principal
ideal ring that is right continuous is Frobenius.* -/
@[dart_ring_theorem]
theorem T_100782 : P_66.left R ∧ P_92.right R → P_18 R := fun ⟨h66, h92⟩ =>
  have : IsPrincipalIdealRing R := h66
  PIRBlocks.P_18_of_P_92_right h92

/-- **T_100782, mirror** (side codes `3:66 ∧ 2:92 ⟹ 0:18`): `T_100782` at `Rᵐᵒᵖ`. -/
theorem T_100782_right : P_66.right R ∧ P_92.left R → P_18 R := fun ⟨h66, h92⟩ =>
  (P_18.symmetric_iff R).mpr
    (T_100782 (R := Rᵐᵒᵖ) ⟨h66, P_92.well_defined (RingEquiv.opOp R) h92⟩)

end DartLean
