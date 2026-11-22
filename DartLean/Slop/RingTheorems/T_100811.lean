module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.RingProperties.P_132.Meta
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Dimension.RatliffFlatDescent
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.Completion.LinearCompactNoetherianComplete
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100811` — UFD ∧ almost maximal ring ∧ Noetherian ⟹ universally catenary

**Lemma** (`AlmostMaximalUFDUC.isDomain_localCompletion_of_quotient`).  Let `(A, 𝔪)` be a
Noetherian local ring and `f ∈ A` a non-zero-divisor such that `A ⧸ fA` is a complete local
domain.  Then `Â` is a domain.  Indeed `Â ⧸ fÂ ≅ (A ⧸ fA)^ = A ⧸ fA` is a domain, `f` is regular on
the flat `A`-module `Â`, so a minimal prime `P ⊆ fÂ` misses `f`; then `P = fP ⊆ 𝔪̂ P`, and
`P = 0` by Nakayama.

**Proof of the rule.**  Universal catenarity is local, and a localization of a universally
catenary ring is universally catenary, so it suffices that `A = R_𝔪` is universally catenary for
every maximal ideal `𝔪`.  If `𝔪 = 0`, `A` is a field.  Otherwise `𝔪` contains a prime element `f`
(UFD).  `R` is an almost maximal domain, hence (Brandal 2.9: W. Brandal, *Almost maximal integral
domains and finitely generated modules*, Trans. AMS 183 (1973), Thm 2.9;
`isLinearlyCompact_localization_quotient`) every `A ⧸ K`, `K ≠ 0`, is linearly compact; so
`A ⧸ fA` is a linearly compact Noetherian local domain, hence complete
(`isAdicComplete_of_isLinearlyCompact`).  By the lemma `Â` is a domain, and `A` is universally
catenary by Ratliff's theorem (H. Matsumura, *Commutative Ring Theory*, Cambridge Stud. Adv.
Math. 8 (1986), Thms 31.6(iv)/31.7;
`RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion`).

This project's own argument (no citable statement),
so `citation: []`. -/

namespace AlmostMaximalUFDUC

section Completion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **Analytic irreducibility from a complete domain quotient by a regular element.** -/
theorem isDomain_localCompletion_of_quotient {f : A} (hreg : IsSMulRegular A f)
    [IsLocalRing (A ⧸ Ideal.span {f})] [IsDomain (A ⧸ Ideal.span {f})]
    [hc : IsAdicComplete (maximalIdeal (A ⧸ Ideal.span {f})) (A ⧸ Ideal.span {f})] :
    IsDomain (localCompletion A) := by
  set J : Ideal A := Ideal.span {f}
  set g : localCompletion A := algebraMap A (localCompletion A) f
  have hJmap : J.map (algebraMap A (localCompletion A)) = Ideal.span {g} := by
    simp [J, g, Ideal.map_span]
  -- `Â ⧸ gÂ ≅ A ⧸ fA` is a domain.
  let e1 := localQuotientAdicCompletionEquiv (R := A) J
  have hbij : Function.Bijective (algebraMap (A ⧸ J)
      (AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J))) :=
    AdicCompletion.of_bijective_iff.mpr hc
  let e2 := RingEquiv.ofBijective _ hbij
  have hdomQ : IsDomain (localCompletion A ⧸ Ideal.span {g}) := by
    have : IsDomain (localCompletion A ⧸ J.map (algebraMap A (localCompletion A))) :=
      (e1.trans e2.symm).toMulEquiv.isDomain
    rwa [hJmap] at this
  have hprime : (Ideal.span {g}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdomQ
  -- `g` is regular on `Â`.
  have : Module.FaithfullyFlat A (localCompletion A) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hgreg : IsSMulRegular (localCompletion A) g := hreg.of_flat
  -- A minimal prime under `gÂ` is zero.
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Ideal.span {g})
  have hgP : g ∉ P := hgreg.notMem_of_mem_minimalPrimes (by
    rwa [Module.annihilator_eq_bot.mpr inferInstance])
  have hgm : g ∈ maximalIdeal (localCompletion A) :=
    le_maximalIdeal hprime.ne_top (Ideal.mem_span_singleton_self g)
  have hPle' : P ≤ maximalIdeal (localCompletion A) • P := by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hPle hx)
    have hb : b ∈ P := (hPmin.1.1.mem_or_mem hx).resolve_right hgP
    rw [mul_comm, smul_eq_mul]
    exact Ideal.mul_mem_mul hgm hb
  have hP0 : P = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ (IsNoetherian.noetherian P) hPle'
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  have hbot : (⊥ : Ideal (localCompletion A)).IsPrime := hP0 ▸ hPmin.1.1
  have := (Ideal.Quotient.isDomain_iff_prime _).mpr hbot
  exact (RingEquiv.quotientBot (localCompletion A)).symm.toMulEquiv.isDomain

end Completion

variable {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]

/-- **At a nonzero maximal ideal, the completion is a domain.** -/
theorem isDomain_localCompletion_localization
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I))
    (m : Ideal R) [hm : m.IsMaximal] (hm0 : m ≠ ⊥) :
    IsDomain (localCompletion (Localization.AtPrime m)) := by
  set A := Localization.AtPrime m
  obtain ⟨f, hfm, hfp⟩ := hm.isPrime.exists_mem_prime_of_ne_bot hm0
  set f' : A := algebraMap R A f
  set J : Ideal A := Ideal.span {f'}
  have hinj : Function.Injective (algebraMap R A) :=
    IsLocalization.injective A m.primeCompl_le_nonZeroDivisors
  have hf0 : f' ≠ 0 := fun h => hfp.ne_zero (hinj (by rw [map_zero]; exact h))
  have hJ0 : J ≠ ⊥ := by
    simpa [J, Ideal.span_singleton_eq_bot] using hf0
  -- `J` is prime.
  have hJprime : J.IsPrime := by
    have hspan : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hfp.ne_zero).mpr hfp
    have hdisj : Disjoint (m.primeCompl : Set R) (Ideal.span {f}) := by
      rw [Set.disjoint_left]
      intro x hx hxf
      exact hx (((Ideal.span_singleton_le_iff_mem m).mpr hfm) hxf)
    have := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl A _ hspan hdisj
    simpa [J, f', Ideal.map_span] using this
  have : IsDomain (A ⧸ J) := (Ideal.Quotient.isDomain_iff_prime J).mpr hJprime
  have : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  -- `A ⧸ J` is linearly compact, hence complete.
  have hhl := isHLocal_of_isLinearlyCompact_quotient hq
  have hlc : IsLinearlyCompact (A ⧸ J) (A ⧸ J) :=
    isLinearlyCompact_localization_quotient hhl hq m hm J hJ0
  have : IsAdicComplete (maximalIdeal (A ⧸ J)) (A ⧸ J) := isAdicComplete_of_isLinearlyCompact hlc
  have hreg : IsSMulRegular A f' := fun a b hab => by
    simpa [smul_eq_mul, mul_right_inj' hf0] using hab
  exact isDomain_localCompletion_of_quotient hreg

/-- **A Noetherian almost maximal UFD is universally catenary.** -/
theorem isUniversallyCatenaryRing
    (hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I)) :
    IsUniversallyCatenaryRing R := by
  have hmax : ∀ (m : Ideal R) [m.IsMaximal],
      IsUniversallyCatenaryRing (Localization.AtPrime m) := by
    intro m hm
    by_cases hm0 : m = ⊥
    · have hmax : maximalIdeal (Localization.AtPrime m) = ⊥ := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
        intro x hx
        rw [hm0, Ideal.mem_bot] at hx
        simp [hx]
      have : IsAdicComplete (maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m) :=
        hmax ▸ inferInstance
      exact isUniversallyCatenaryRing_of_isAdicComplete _
    · have := isDomain_localCompletion_localization hq m hm0
      exact RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion _
  refine isUniversallyCatenaryRing_of_localization_atPrime fun p hp => ?_
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hle : m.primeCompl ≤ p.primeCompl := fun x hx hxp => hx (hpm hxp)
  let _ : Algebra (Localization.AtPrime m) (Localization.AtPrime p) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ m.primeCompl p.primeCompl hle
  have : IsScalarTower R (Localization.AtPrime m) (Localization.AtPrime p) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ m.primeCompl p.primeCompl hle
  have : IsLocalization (p.primeCompl.map (algebraMap R (Localization.AtPrime m)))
      (Localization.AtPrime p) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ m.primeCompl p.primeCompl hle
  exact (hmax m).of_isLocalization (p.primeCompl.map (algebraMap R (Localization.AtPrime m)))
    (Localization.AtPrime p)

end AlmostMaximalUFDUC

variable {R : Type u} [Ring R]

/-- **T_100811** (matching `T_100811/LOG.yaml`, side codes `0:114 ∧ 0:174 ∧ 2:64 ⟹ 0:132`):
*UFD ∧ almost maximal ring ∧ Noetherian ⟹ universally catenary.* -/
@[dart_ring_theorem]
theorem T_100811 : P_114 R ∧ P_174 R ∧ P_64.left R → P_132 R := by
  rintro ⟨⟨hc, hdom, hufm⟩, ⟨_, h174⟩, h64⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := h64
  refine ⟨hc, AlmostMaximalUFDUC.isUniversallyCatenaryRing fun I hI => ?_⟩
  obtain ⟨_, hlc⟩ := h174 I hI
  exact (p170_left_iff_isLinearlyCompact (R ⧸ I)).mp hlc

/-- **T_100811, mirror** (side codes `0:114 ∧ 0:174 ∧ 3:64 ⟹ 0:132`). -/
theorem T_100811_right : P_114 R ∧ P_174 R ∧ P_64.right R → P_132 R := by
  rintro ⟨h114, h174, h64⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_132).mpr
    (T_100811 (R := Rᵐᵒᵖ) ⟨P_114.symmetric h114, P_174.symmetric h174, h64⟩)

end DartLean
