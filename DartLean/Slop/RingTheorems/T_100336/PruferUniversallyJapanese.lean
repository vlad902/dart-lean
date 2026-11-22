module

public import DartLean.Slop.Excellence.NagataDimOne
public import DartLean.Slop.Valuation.Prufer

@[expose] public section

universe u

namespace DartLean

namespace PruferJapanese

/-!
# Universally Japanese Prüfer domains: the Noetherian (Dedekind) case

Lyu (*The Japanese and universally Japanese properties for valuation rings and Prüfer domains*,
J. Algebra 2025, arXiv:2502.12357, Theorem 4) proves that a Prüfer domain which is N-2 is
universally Japanese. This file proves the Noetherian special case, where a Prüfer domain is a
Dedekind domain and the claim is Nagata's classical dimension-one theorem
(`P139.isJapanese_of_finiteType_of_isJapanese_of_krullDimLE_one`, Stacks 0334).
-/

/-- A Noetherian Prüfer domain has Krull dimension `≤ 1`: its localizations at maximal ideals are
Noetherian valuation rings, hence principal ideal domains. -/
theorem krullDimLE_one_of_prufer_of_isNoetherianRing {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hpr : ∀ I : Ideal R, I.FG → Module.Projective R I) :
    Ring.KrullDimLE 1 R :=
  Ring.krullDimLE_of_isLocalization_maximal (fun P _ => Localization.AtPrime P) fun P hPm => by
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
    have : ValuationRing (Localization.AtPrime P) := valuationRing_localization_atPrime hpr P
    have : IsNoetherianRing (Localization.AtPrime P) :=
      IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    have : IsPrincipalIdealRing (Localization.AtPrime P) :=
      ((IsBezout.tfae (R := Localization.AtPrime P)).out 1 2).mp this
    infer_instance

/-- **Lyu Thm 4, Noetherian case.** A Noetherian N-2 Prüfer domain (i.e. an N-2 Dedekind
domain) is universally Japanese: every finite-type domain over it is N-2. -/
theorem isJapanese_of_finiteType_of_prufer_of_isNoetherianRing {D A : Type u} [CommRing D]
    [IsDomain D] [IsNoetherianRing D] (hpr : ∀ I : Ideal D, I.FG → Module.Projective D I)
    (hJ : P138.IsJapanese D) [CommRing A] [Algebra D A] [IsDomain A]
    (hft : Algebra.FiniteType D A) : P138.IsJapanese A := by
  have := krullDimLE_one_of_prufer_of_isNoetherianRing hpr
  exact P139.isJapanese_of_finiteType_of_isJapanese_of_krullDimLE_one hJ hft

end PruferJapanese

end DartLean
