module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Divisibility.PIRSocleFactor

@[expose] public section

universe u

namespace DartLean

/-! # `T_101203` — left principal ideal ring ∧ simple right socle ⟹ right simple-injective

**Proof.**  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123,
Springer 1970, Ch. II Thms 4.1, 4.2) `R ≅ ∏ R ⧸ T i` with primary factors, and right
simple-injectivity is decided on the factors `B` with nonzero right socle, which are left Artinian
(`PIRSocleFactor.P_107_right_of_factors`).  The simple right socle of `R` restricts to `B`
(`PIRSocleFactor.P_98_left_of_pi`).  Then (`PIRSocleFactor.P_107_left_of_P_98_right`):

* `B` has only trivial idempotents (the simple essential right socle lies in both `eB` and
  `(1-e)B`), so by Fitting's lemma `B` is local;
* if `B b` is a minimal left ideal then `J b = 0`, so `b = c w` with `c` a unit, where
  `r(J) = B w` is principal and two-sided; hence `b B ⊆ B b`, and nilpotency of `J` gives
  `b J = 0`; so `b B` is a minimal right ideal, i.e. the right socle;
* the right socle lies in `a B` for every `a ≠ 0`, so `b ∈ a B`: `B` is left simple-injective
  (`PIRSimpleInjective.P_107_left_of_elemSI`).

A left Artinian left simple-injective ring is quasi-Frobenius (`MinInjSemiprimary.P_19_of_P_107_left`,
T_100472), hence right simple-injective.

Citation: none found (cf. Jategaonkar LNM 123,
Nicholson–Yousif *Quasi-Frobenius Rings*); the rule is this project's assembly.
-/

variable {R : Type u} [Ring R]

/-- **T_101203** (matching `T_101203/LOG.yaml`, side codes `2:66 ∧ 3:98 ⟹ 3:107`): *a left
principal ideal ring with simple right socle is right simple-injective.* -/
@[dart_ring_theorem]
theorem T_101203 : P_66.left R ∧ P_98.right R → P_107.right R := by
  rintro ⟨h66, h98⟩
  change IsPrincipalIdealRing R at h66
  refine PIRSocleFactor.P_107_right_of_factors fun ι _ T _ φ i W _ s _ _ _ h100 => ?_
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  let ψ : Rᵐᵒᵖ ≃+* ∀ j, (R ⧸ T j)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun j => R ⧸ T j)
  have h98' : P_98.right (R ⧸ T i) :=
    PIRSocleFactor.P_98_left_of_pi (P_98.well_defined ψ h98) i h100
  exact PIRSocleFactor.P_107_right_of_P_107_left (PIRSocleFactor.P_107_left_of_P_98_right h98')

/-- **T_101203, mirror** (side codes `3:66 ∧ 2:98 ⟹ 2:107`): `T_101203` at `Rᵐᵒᵖ`. -/
theorem T_101203_right : P_66.right R ∧ P_98.left R → P_107.left R := fun ⟨h66, h98⟩ ↦
  P_107.well_defined (RingEquiv.opOp R).symm
    (T_101203 (R := Rᵐᵒᵖ) ⟨h66, P_98.well_defined (RingEquiv.opOp R) h98⟩)

end DartLean
