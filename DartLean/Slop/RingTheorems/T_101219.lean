module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.CSContinuous.LeftPIRQuasiContinuous

@[expose] public section

universe u

namespace DartLean

/-! # `T_101219` — left principal ideal ring ∧ right quasi-continuous ⟹ Ikeda–Nakayama (both sides)

*Ring is principal ideal ring on the left AND ring is quasi-continuous on the right ===> ring is
Ikeda-Nakayama on the left and right.*

**Proof** (`LeftPIRQC.P_106_of_P_109_right`, which gives both sides at once).  By Johnson's
decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123, Springer 1970, Ch. II
Thm 4.1; `PIRPrimaryOre.exists_ringEquiv_pi_primary`) `R ≅ ∏ R ⧸ T i` with primary factors `B`
(a nilpotent two-sided `W` with `B ⧸ W` prime); right quasi-continuity passes to the factors and
Ikeda–Nakayama back to the product (`MP_6_P_106`).
* **`B` not prime**: right CS ∧ left Noetherian gives finite right uniform dimension; for `W² ≠ 0`
  `B` is left Artinian (`PIRPrimaryOre.isArtinianRing_of_sq_ne_bot`); for `W² = 0`, `W = B w`,
  right CS makes `c B` essential for every `c` with regular residue, which (with `W` nonsingular
  over `B ⧸ W` and the uniform dimension) forbids `c k = 0` for `0 ≠ k ∈ W`, so `ℓ(w) ⊆ W` by the
  rank trick and Steps 2–4 of the `PIRPrimaryOre` argument make `B ⧸ W` semisimple.  So `B` is
  left Artinian, quasi-Frobenius (`PIRPrimaryQF.P_19_of_isCSRing_op`), self-injective on both
  sides, hence Ikeda–Nakayama on both sides.
* **`B` prime**: without nontrivial idempotents `B_B` is uniform (CS), so `B` is a domain (right
  nonsingular), left uniform (left Noetherian) and right uniform: Ikeda–Nakayama on both sides.
  With a nontrivial idempotent `e`, every idempotent `ε + x` (`x ∈ (1 - ε) Q ε`) of the two-sided
  classical quotient ring `Q` lies in `B` (S. H. Mohamed, B. J. Müller, *Continuous and Discrete
  Modules*, LMS LN 147, CUP 1990, Thm 2.8, reproved elementwise: `B ∩ f Q` and `B ∩ (1 - f) Q` are
  closed, hence summands, with essential direct sum, hence complementary by quasi-continuity);
  simplicity of `Q` then puts all of `Q` in `B`, so `B` is semisimple.

The Morita / maximal-quotient-ring steps are replaced by elementwise arguments.  Citation: none
found (see Jategaonkar LNM 123 and Mohamed–Müller LMS LN 147); the rule is this project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101219** (matching `T_101219/LOG.yaml`, side codes `2:66 ∧ 3:109 ⟹ 1:106`): *a left
principal ideal ring that is right quasi-continuous is left and right Ikeda–Nakayama.* -/
@[dart_ring_theorem]
theorem T_101219 : P_66.left R ∧ P_109.right R → P_106.left R ∧ P_106.right R := by
  rintro ⟨h66, h109⟩
  change IsPrincipalIdealRing R at h66
  exact LeftPIRQC.P_106_of_P_109_right h109

/-- **T_101219, mirror** (side codes `3:66 ∧ 2:109 ⟹ 1:106`): `T_101219` at `Rᵐᵒᵖ`. -/
theorem T_101219_right : P_66.right R ∧ P_109.left R → P_106.left R ∧ P_106.right R :=
  fun ⟨h66, h109⟩ ↦
    have h := T_101219 (R := Rᵐᵒᵖ) ⟨h66, P_109.well_defined (RingEquiv.opOp R) h109⟩
    ⟨P_106.well_defined (RingEquiv.opOp R).symm h.2, h.1⟩

end DartLean
