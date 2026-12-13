module

public import DartLean.Slop.Completion.AdicCompletionLinearlyCompact
public import DartLean.Slop.Completion.LinearCompactNoetherianComplete
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.Completion.MaximalNormalCompletion
public import DartLean.Slop.Completion.MaximalRingLemmaX
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.RingTheory.Coherent.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_101936` — a maximal normal domain is analytically normal

**Statement.**  *"ring is maximal ring AND ring is normal domain ===> ring is analytically
normal"*.  Let `R` be a commutative linearly compact integrally closed domain; it is local
(Zelinsky).  Its `𝔪`-adic completion is `R ⧸ ⋂ₙ 𝔪ⁿ` (`adicCompletionEquivOfP_170`).

**Proof.**
* Noetherian case: `R` is complete, so `⋂ₙ 𝔪ⁿ = 0` and `R̂ = R` is normal.
* Otherwise, it suffices that every `a ∉ ⋂ₙ 𝔪ⁿ` is comparable under divisibility with every
  element: then `⋂ₙ 𝔪ⁿ` is prime and `R ⧸ ⋂ₙ 𝔪ⁿ` is a valuation domain
  (`MaximalNormal.isNormalRing_quotient_of_dvd_total`).
  - If `R` is not completely integrally closed, some nonzero nonunit `u` has `⋂ uⁿR ≠ 0`, and
    `MaximalRing.mem_or_inv_mem_of_almostIntegral` (the chart `R[t]` is linearly compact, hence
    local, so `t` or `1 - t` is a unit there) gives the comparability.
  - If `R` is completely integrally closed, `MaximalRingLemmaX.valuationRing_or_isNoetherianRing`
    makes `R` a valuation domain, since it is not Noetherian; its proof runs an ACCP-failure chain
    that contradicts the ideal-antichain lemma via a DVR localisation `R_Q`.

**Citation.**  None; this is this project's own argument.
-/

open IsLocalRing

namespace MaximalNormal

variable {R : Type u} [CommRing R]

/-- An integrally closed domain is a normal ring. -/
theorem isNormalRing_of_isIntegrallyClosed [IsDomain R] [IsIntegrallyClosed R] :
    IsNormalRing R := fun p _ =>
  ⟨inferInstance, isIntegrallyClosed_of_isLocalization (S := Localization.AtPrime p)
    p.primeCompl p.primeCompl_le_nonZeroDivisors⟩

/-- For a non-Noetherian linearly compact integrally closed local domain, `R ⧸ ⋂ₙ 𝔪ⁿ` is a
normal ring. -/
theorem isNormalRing_quotient_of_not_isNoetherianRing [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] (hlc : IsLinearlyCompact R R) (hN : ¬ IsNoetherianRing R) :
    IsNormalRing (R ⧸ RingHom.ker (algebraMap R (AdicCompletion (maximalIdeal R) R))) :=
  isNormalRing_quotient_of_lemmaX hlc hN (MaximalRingLemmaX.valuationRing_or_isNoetherianRing hlc)

end MaximalNormal

variable {R : Type u} [Ring R]

/-- **T_101936**: a maximal normal domain is analytically normal. -/
@[dart_ring_theorem]
theorem T_101936 : P_171 R ∧ P_127 R → P_119 R := by
  rintro ⟨⟨hc, hlc⟩, ⟨_, hdom, hic⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hlc' : IsLinearlyCompact R R := hlc
  have : IsDomain R := hdom
  have : IsIntegrallyClosed R := hic
  have : IsLocalRing R := isLocalRing_of_isLinearlyCompact hlc'
  refine ⟨hc, inferInstance, ?_⟩
  refine IsNormalRing.of_ringEquiv' (adicCompletionEquivOfP_170 hlc (maximalIdeal R)) ?_
  by_cases hN : IsNoetherianRing R
  · have := isAdicComplete_of_isLinearlyCompact hlc'
    have hker : RingHom.ker (algebraMap R (AdicCompletion (maximalIdeal R) R)) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact (Ideal.mem_bot).mpr (AdicCompletion.of_injective _ _
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm))
    rw [hker]
    exact IsNormalRing.of_ringEquiv' (RingEquiv.quotientBot R).symm
      MaximalNormal.isNormalRing_of_isIntegrallyClosed
  · exact MaximalNormal.isNormalRing_quotient_of_not_isNoetherianRing hlc' hN

end DartLean
