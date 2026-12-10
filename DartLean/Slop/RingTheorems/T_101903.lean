module

public import DartLean.Slop.Divisibility.PIRMininjective
public import DartLean.Slop.Injectivity.MininjectiveSimpleInjectiveHelpers
public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.Slop.RingTheorems.T_645
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101903` — a left principal ideal ring that is left mininjective is left simple-injective

**Statement** (`T_101903/LOG.yaml`, side codes `2:66 ∧ 2:179 ⟹ 2:107`).

**Proof.**
1. Johnson's decomposition (Jategaonkar, *Left Principal Ideal Rings*, LNM 123, Ch. II 4.1–4.2;
   `PIRSocleFactor.exists_primary_decomposition`): `R ≅ ∏ Bᵢ`, finitely many primary left PIRs.
2. Left simple-injectivity of a product is factorwise (`PIRSocleFactor.P_107_left_pi`), and each
   `Bᵢ` is left mininjective (`MinInjSIHelpers.P_179_left_of_pi`).
3. If `soc(Bᵢ) = 0`, `Bᵢ` is vacuously left simple-injective.  Otherwise `T_645` (mirror) gives
   `soc(Bᵢ)` nonzero on the right, so `Bᵢ` is left Artinian
   (`PIRSocleFactor.isArtinianRing_of_primary`).  `Bᵢ` is right mininjective by `T_101885`
   (`PIRMininjective.P_179_right_of_isPrincipalIdealRing`), and left Artinian gives ACC on left
   annihilators and essential left socle, so `Bᵢ` is quasi-Frobenius (Shen–Chen, Theorem 2.13,
   `MinInjArtinian.P_19_of_P_179_left`), hence left self-injective and left simple-injective.

No published source is known. -/

variable {R : Type u} [Ring R]

/-- **T_101903** (`2:66 ∧ 2:179 ⟹ 2:107`): *a left principal ideal ring that is left mininjective
is left simple-injective.* -/
@[dart_ring_theorem]
theorem T_101903 : P_66.left R ∧ P_179.left R → P_107.left R := by
  rintro ⟨h66, hmi⟩
  change IsPrincipalIdealRing R at h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact P_107_left_of_socle_eq_bot (Subsingleton.elim _ _)
  obtain ⟨ι, hι, T, hT2, ⟨φ⟩, hprim⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  refine P_107.well_defined φ.symm (PIRSocleFactor.P_107_left_pi _ fun i => ?_)
  have hmi_i : P_179.left (R ⧸ T i) :=
    MinInjSIHelpers.P_179_left_of_pi (P_179.well_defined φ hmi) i
  obtain ⟨W, hW2, ⟨s, hs⟩, hWp⟩ := hprim i
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  by_cases h100 : P_100.left (R ⧸ T i)
  · have hart : IsArtinianRing (R ⧸ T i) :=
      PIRSocleFactor.isArtinianRing_of_primary W hs hWp (T_645_left ⟨hmi_i, h100⟩)
    have : IsNoetherianRing (R ⧸ T i) :=
      IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr inferInstance
    have h89 : P_89.left (R ⧸ T i) := DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance
    have h101 : P_101.left (R ⧸ T i) := NY422.isEssential_socle
    have hR' : P_179.right (R ⧸ T i) := PIRMininjective.P_179_right_of_isPrincipalIdealRing
    have h19 : P_19 (R ⧸ T i) := MinInjArtinian.P_19_of_P_179_left hmi_i hR' h89 h101
    exact P_107_left_of_P_80_left h19.2
  · exact P_107_left_of_socle_eq_bot (not_not.mp h100)

end DartLean
