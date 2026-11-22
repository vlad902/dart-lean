module

public import DartLean.Slop.RingTheorems.T_100484
public import DartLean.Slop.RingTheorems.T_100200
public import DartLean.Slop.RingTheorems.T_306
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Gorenstein

@[expose] public section

universe u

namespace DartLean

namespace PIRLocal

/-- **A commutative principal ideal ring is Gorenstein.** At a prime `p`, either `R_p` is
regular (`isRegularLocalRing_localization`), hence Gorenstein local, or `p` is a minimal prime,
so `R_p` is an Artinian principal ideal ring, hence quasi-Frobenius (`T_100200_PIR`), hence
self-injective, of injective dimension `0`. -/
theorem isGorensteinRing (R : Type u) [CommRing R] [IsPrincipalIdealRing R] :
    IsGorensteinRing R := by
  refine (isGorensteinRing_def R).mpr fun p hp => ?_
  by_cases h : p.IsMaximal ∧ p ∈ minimalPrimes R
  · have : IsPrincipalIdealRing (Localization.AtPrime p) :=
      isPrincipalIdealRing_localization p.primeCompl inferInstance
    have : IsNoetherianRing (Localization.AtPrime p) :=
      IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
    have : Ring.KrullDimLE 0 (Localization.AtPrime p) := by
      rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p,
        Ideal.height_eq_zero_iff.mpr h.2]
      rfl
    have : IsArtinianRing (Localization.AtPrime p) :=
      IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have hl : P_66.left (Localization.AtPrime p) :=
      (inferInstance : IsPrincipalIdealRing (Localization.AtPrime p))
    have hA : P_63.left (Localization.AtPrime p) :=
      (inferInstance : IsArtinianRing (Localization.AtPrime p))
    obtain ⟨-, hinj⟩ := T_100200_PIR ⟨⟨hl, P_66.well_defined (RingEquiv.toOpposite _) hl⟩, hA⟩
    exact (isGorensteinLocalRing_def _).mpr (T_306.injectiveDimension_ne_top_of_injective _ hinj)
  · have := isRegularLocalRing_localization p h
    exact IsRegularLocalRing.isGorensteinLocalRing _

end PIRLocal

/-- **T_100483** (not a DaRT `LOG` id; the proposed row is `T_100483/LOG.yaml`): *"ring is
commutative AND ring is principal ideal ring on the left `===>` ring is Gorenstein."*

**Source.** H. Matsumura, *Commutative Ring Theory*, Theorem 18.1 (a zero-dimensional Noetherian
local ring is Gorenstein iff its socle is simple; a regular local ring is Gorenstein, (5')), applied
to each `R_p`, which is a DVR, a field, or an Artinian local PIR (uniserial, simple socle).

**Proof here.** At a prime `p` that is not both maximal and minimal, `R_p` is regular
(`PIRLocal.isRegularLocalRing_localization`, see `T_100484`), hence Gorenstein local
(`IsRegularLocalRing.isGorensteinLocalRing`, mathlib PR #46236). At a minimal prime, `R_p` is an
Artinian PIR, hence quasi-Frobenius by Faith's Prop. 25.4.6B (`T_100200_PIR`), so self-injective and
of injective dimension `0` (`T_306.injectiveDimension_ne_top_of_injective`). Not via the socle.

**Commutativity is added.** `P_66` is not `commutative_only` while `P_121` is. **Strengthening.**
The original row has PIR on both sides; one side suffices. -/
@[dart_ring_theorem]
theorem T_100483 {R : Type u} [Ring R] (h : P_1 R ∧ P_66.left R) : P_121 R := by
  obtain ⟨hc, hpir⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsPrincipalIdealRing R := hpir
  exact ⟨hc', inferInstance, PIRLocal.isGorensteinRing R⟩

end DartLean
