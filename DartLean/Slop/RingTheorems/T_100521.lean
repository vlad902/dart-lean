module

public import DartLean.Slop.Products.PiContinuous
public import DartLean.Slop.Divisibility.PIRGoldieDecomposition
public import DartLean.Slop.Annihilators.SemiprimePIRBaer

@[expose] public section

universe u

namespace DartLean

/-! # `T_100521` — a principal ideal ring (both sides) is CS (both sides)

**Citation** (`T_100521/CITE.yaml`): A. W. Goldie, *Non-commutative principal ideal rings*,
Arch. Math. 13 (1962) 213–221, Lemma 1.2, Lemma 3.5, Theorem C and its Corollary.

**Proof** (`isCSRing_of_isPrincipalIdealRing`).
* Goldie's Theorem C (`PIRGoldieDecomposition.exists_ringEquiv_pi`): `R ≅ ∏ R ⧸ T i`, each factor
  a two-sided principal ideal ring that is prime or Artinian (the Artinian case is Goldie's
  Lemma 3.5, `PIRSimpleInjective.isArtinianRing_of_nilpotent_prime`).
* A prime (indeed semiprime) factor is Baer by Goldie's Lemma 1.2
  (`SemiprimePIRBaer.P_7_of_semiprime`) and left cononsingular, hence left CS by Chatters–Khuri
  (`SemiprimePIRBaer.isCSRing_of_semiprime`).
* An Artinian factor is QF (`T_100200_PIR`, Köthe–Asano–Nakayama), hence self-injective, hence CS.
* A finite product of CS rings is CS (`PiCont.isCSRing_pi`).

**Statement vs. entry.**  Same as the entry.  Both sides of the PIR hypothesis are used for one
side of the conclusion (only in the Artinian factors, through `T_100200_PIR`); the one-sided
strengthening is false (`R_100353`, `M₂(k[x;σ]/(x²))`). -/

variable {R : Type u} [Ring R]

/-- A principal ideal ring (both sides) is left CS. -/
theorem isCSRing_of_isPrincipalIdealRing [IsPrincipalIdealRing R] [IsPrincipalIdealRing Rᵐᵒᵖ] :
    IsCSRing R := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · intro N
    refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun K _ hK => absurd (Subsingleton.elim K ⊥) hK⟩
  obtain ⟨m, T, hT, ⟨e⟩, hfac⟩ := PIRGoldieDecomposition.exists_ringEquiv_pi (R := R)
  refine DartLean.isCSRing_of_ringEquiv' e.symm (PiCont.isCSRing_pi fun i => ?_)
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  have : IsPrincipalIdealRing (R ⧸ T i)ᵐᵒᵖ :=
    PIRGoldieDecomposition.isPrincipalIdealRing_op_quotient (T i)
  rcases hfac i with hprime | hart
  · exact SemiprimePIRBaer.isCSRing_of_semiprime (Goldie.semiprime_of_prime hprime)
  · have h19 : P_19 (R ⧸ T i) :=
      T_100200_PIR ⟨⟨(inferInstance : IsPrincipalIdealRing (R ⧸ T i)),
        (inferInstance : IsPrincipalIdealRing (R ⧸ T i)ᵐᵒᵖ)⟩, hart⟩
    exact isCSRing_of_injective h19.2

/-- **T_100521** (side codes `1 ⟹ 1`): *principal ideal ring (both sides) ⟹ CS (both sides)*. -/
@[dart_ring_theorem]
theorem T_100521 : P_66.left R ∧ P_66.right R → P_110.left R ∧ P_110.right R := by
  rintro ⟨h66l, h66r⟩
  have : IsPrincipalIdealRing R := h66l
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66r
  have : IsPrincipalIdealRing Rᵐᵒᵖᵐᵒᵖ :=
    IsPrincipalIdealRing.of_surjective (RingEquiv.opOp R).toRingHom (RingEquiv.opOp R).surjective
  exact ⟨fun I _ => isCSRing_of_isPrincipalIdealRing I,
    fun I _ => isCSRing_of_isPrincipalIdealRing (R := Rᵐᵒᵖ) I⟩

end DartLean
