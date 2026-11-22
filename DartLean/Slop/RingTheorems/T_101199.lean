module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Divisibility.PIRSocleFactor

@[expose] public section

universe u

namespace DartLean

/-! # `T_101199` — left principal ideal ring ∧ nonzero right socle ⟹ nonzero left socle

**Proof.**  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123,
Springer 1970, Ch. II Thms 4.1, 4.2; `PIRSocleFactor.exists_primary_decomposition`) `R` is a finite
product of primary left PIRs `R ⧸ T i`.  The right socle of a product is the product of the right
socles (`PiSocle.socle_le_pi`), so some factor has nonzero right socle.  That factor is left
Artinian (`PIRSocleFactor.isArtinianRing_of_primary`: the right annihilator `B t` of the right
socle is nilpotent by Johnson's third theorem, and `B ⧸ B t` is semisimple), so it has a minimal
left ideal, which is a minimal left ideal of `R`.

Citation: none found (cf. Jategaonkar LNM 123, Goldie 1962); the rule is this project's assembly of Jategaonkar's structure theory.

-/

variable {R : Type u} [Ring R]

open MulOpposite

/-- **T_101199** (matching `T_101199/LOG.yaml`, side codes `2:66 ∧ 3:100 ⟹ 2:100`): *a left
principal ideal ring with nonzero right socle has nonzero left socle.* -/
@[dart_ring_theorem]
theorem T_101199 : P_66.left R ∧ P_100.right R → P_100.left R := by
  rintro ⟨h66, h100⟩
  change IsPrincipalIdealRing R at h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · exfalso
    have : Subsingleton Rᵐᵒᵖ := MulOpposite.op_injective.subsingleton
    exact h100 (Subsingleton.elim _ _)
  obtain ⟨ι, hι, T, hT2, ⟨φ⟩, hprim⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  let ψ : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun i => R ⧸ T i)
  have h100' : Ring.socle (∀ i, (R ⧸ T i)ᵐᵒᵖ) ≠ ⊥ := P_100.well_defined ψ h100
  obtain ⟨i, hi⟩ : ∃ i, Ring.socle (R ⧸ T i)ᵐᵒᵖ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply h100'
    refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot _).mpr (funext fun j => ?_)
    have := (Ideal.mem_pi _ _).mp (PiSocle.socle_le_pi hx) j
    rwa [hall j, Submodule.mem_bot] at this
  obtain ⟨W, hW2, ⟨s, hs⟩, hWp⟩ := hprim i
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (R ⧸ T i) := PIRSocleFactor.isArtinianRing_of_primary W hs hWp hi
  have : Nontrivial (R ⧸ T i) := by
    obtain ⟨z, -, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    exact ⟨⟨z.unop, 0, fun h => hz0 (by rw [← op_unop z, h, op_zero])⟩⟩
  have hsoc : Ring.socle (R ⧸ T i) ≠ ⊥ := fun h => not_isArtinianRing_of_socle_eq_bot h ‹_›
  have : Ring.socle (∀ j, R ⧸ T j) ≠ ⊥ := fun h =>
    PiSocle.singleI_ne_bot hsoc (le_bot_iff.mp (h ▸ PiSocle.singleI_socle_le i))
  exact P_100.well_defined φ.symm this

/-- **T_101199, mirror** (side codes `3:66 ∧ 2:100 ⟹ 3:100`): `T_101199` at `Rᵐᵒᵖ`. -/
theorem T_101199_right : P_66.right R ∧ P_100.left R → P_100.right R := fun ⟨h66, h100⟩ ↦
  T_101199 (R := Rᵐᵒᵖ) ⟨h66, P_100.well_defined (RingEquiv.opOp R) h100⟩

end DartLean
