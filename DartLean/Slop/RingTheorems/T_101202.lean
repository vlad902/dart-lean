module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Divisibility.PIRSocleFactor

@[expose] public section

universe u

namespace DartLean

/-! # `T_101202` — left principal ideal ring ∧ left simple-injective ⟹ right simple-injective

**Proof.**  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123,
Springer 1970, Ch. II Thms 4.1, 4.2) `R ≅ ∏ R ⧸ T i` with primary factors, and right
simple-injectivity is decided factorwise (`PIRSocleFactor.P_107_right_of_factors`, using that
`P_107` passes to products): factors with zero right socle are vacuously right simple-injective,
and a factor `B` with nonzero right socle is left Artinian
(`PIRSocleFactor.isArtinianRing_of_primary`).  Left simple-injectivity passes from `R` to `B`
(`PIRSocleFactor.P_107_left_of_pi`).  A left Artinian left simple-injective ring has ACC on left
annihilators and essential left socle, so it is quasi-Frobenius (Shen–Chen, mirrored:
`MinInjSemiprimary.P_19_of_P_107_left`, T_100472), hence right self-injective and right
simple-injective.

Citation: none found (cf. Jategaonkar LNM 123,
Nicholson–Yousif *Quasi-Frobenius Rings*); the rule is this project's assembly.  The converse
fails: under a left PIR, right simple-injectivity says nothing about the factors with zero right
socle.
-/

variable {R : Type u} [Ring R]

/-- **T_101202** (matching `T_101202/LOG.yaml`, side codes `2:66 ∧ 2:107 ⟹ 3:107`): *a left
principal ideal ring that is left simple-injective is right simple-injective.* -/
@[dart_ring_theorem]
theorem T_101202 : P_66.left R ∧ P_107.left R → P_107.right R := by
  rintro ⟨h66, h107⟩
  change IsPrincipalIdealRing R at h66
  refine PIRSocleFactor.P_107_right_of_factors fun ι _ T _ φ i W _ s _ _ _ _ => ?_
  exact PIRSocleFactor.P_107_right_of_P_107_left
    (PIRSocleFactor.P_107_left_of_pi (P_107.well_defined φ h107) i)

/-- **T_101202, mirror** (side codes `3:66 ∧ 3:107 ⟹ 2:107`): `T_101202` at `Rᵐᵒᵖ`. -/
theorem T_101202_right : P_66.right R ∧ P_107.right R → P_107.left R := fun ⟨h66, h107⟩ ↦
  P_107.well_defined (RingEquiv.opOp R).symm (T_101202 (R := Rᵐᵒᵖ) ⟨h66, h107⟩)

end DartLean
