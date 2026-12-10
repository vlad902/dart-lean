module

public import DartLean.Slop.Completion.MaximalRingReduction
public import DartLean.Slop.Completion.LinearCompactNoetherianComplete
public import DartLean.Slop.Excellence.J2LocalDomainCone
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Completion.MaximalJapaneseNonValuation
public import DartLean.Slop.Excellence.FinitePruferCover

@[expose] public section

universe u

namespace DartLean

/-! # `T_101935` — an N-2 maximal ring is universally Japanese

**Statement.**  *"ring is N-2 AND ring is maximal ring ===> ring is universally Japanese"*.
Let `A` be an N-2 (Japanese) domain that is linearly compact; it is local (Zelinsky).

**Proof.**
* Noetherian case: a Noetherian linearly compact local ring is complete, and complete Noetherian
  local rings are universally Japanese (`J2LocalDomain.P_139_of_isAdicComplete`; Matsumura,
  *Commutative Ring Theory*, §32).
* Otherwise the normalization `S` of `A` is finite over `A`, linearly compact, local, normal, N-2
  and not Noetherian, and it is a valuation ring
  (`MaximalJapanese.valuationRing_integralClosure`).  The elements `x ≠ 0` with `⋂ xⁿS ≠ 0` are
  comparable with everything (`MaximalRing.mem_or_inv_mem_of_almostIntegral`), so the others form
  a divided prime `Q`; `MaximalRingLemmaX.valuationRing_or_isNoetherianRing` applies to `S_Q`, and
  a Kummer extension `K(f^{1/p})`, `p ∈ {2, 3}`, rules out a Noetherian `S_Q` via N-2.
* A Japanese domain whose normalization is a valuation ring is universally Japanese
  (`FinitePruferCover.P_139_of_valuationRing_integralClosure`), using S. Lyu, *The Japanese and
  universally Japanese properties for valuation rings and Prüfer domains*, J. Algebra 688 (2026)
  718–734, Theorem 4 and Lemma 28 (formalized in `T_100336`).

**Citation.**  None for the rule; the argument is this project's own, and the valuation step uses
Lyu 2026.
-/

open IsLocalRing

variable {R : Type u} [Ring R]

/-- A non-Noetherian N-2 linearly compact domain is universally Japanese. -/
theorem T_101935_not_isNoetherianRing (h138 : P_138 R) (h171 : P_171 R)
    (hN : ¬ P_64.left R) :
    P_139 R :=
  T_101935_not_isNoetherianRing_of_valuation h138 h171 hN
    FinitePruferCover.P_139_of_valuationRing_integralClosure

/-- **T_101935**: an N-2 maximal ring is universally Japanese. -/
@[dart_ring_theorem]
theorem T_101935 : P_138 R ∧ P_171 R → P_139 R := by
  rintro ⟨h138, h171⟩
  obtain ⟨hc, hlc⟩ := h171
  let : CommRing R := IsMulCommutative.instCommRing
  by_cases hN : IsNoetherianRing R
  · obtain ⟨_, hdom, -⟩ := h138
    have : IsDomain R := hdom
    have hlc' : IsLinearlyCompact R R := hlc
    have : IsLocalRing R := isLocalRing_of_isLinearlyCompact hlc'
    have := isAdicComplete_of_isLinearlyCompact hlc'
    exact J2LocalDomain.P_139_of_isAdicComplete R
  · exact T_101935_not_isNoetherianRing h138 ⟨hc, hlc⟩ hN

end DartLean
