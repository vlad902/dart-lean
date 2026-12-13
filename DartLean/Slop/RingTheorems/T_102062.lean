module

public import DartLean.Slop.RingTheorems.T_102062.SeparationPrime
public import DartLean.Slop.RingProperties.P_124.Def

@[expose] public section

namespace DartLean

/-! # Atomic linearly compact domains are J-1

For each denominator admitting a nonzero common multiple of its powers, the corresponding
principal localization is again a linearly compact local domain. The intersection of the
contracted maximal ideals is the separation prime. When this prime is attained in a principal
chart, the open regular locus of the chart gives the regular locus of the original ring.
At nonattainment, the adic kernel contains no atoms and its Artinian chart quotients
force the separation prime to be nonzero. A Noetherian separation localization would
then admit a dominating discrete valuation ring. Compactness bounds the relevant
leading grades in a finite type algebra over the separation quotient. Division forces
that algebra to contain the fraction field, contradicting nonattainment. The
localization dichotomy gives a nonzero conductor and the closed singular locus descends.

Linear compactness background is from D. Zelinsky, *Linearly compact modules and rings*,
Amer. J. Math. 75 (1953), 79–90. No published source is known for the implication; the proof
is this project's own.
-/

open AtomicCompactDomain

variable {R : Type*} [Ring R]

/-- An atomic linearly compact domain has an open regular locus. -/
@[dart_ring_theorem]
theorem T_102062 : P_124 R ∧ P_170.left R → P_141 R := by
  rintro ⟨⟨hc, hdom, hatomic⟩, hLC⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsDomain R := hdom
  have hlc : IsLinearlyCompact R R := hLC
  let : IsLocalRing R := isLocalRing_of_isLinearlyCompact hlc
  refine ⟨hc, ?_⟩
  by_cases hatt : ∃ s : deepDenominators R,
    chartPrime hlc.isAB5Star s = separationPrime hlc.isAB5Star
  · obtain ⟨s, hs⟩ := hatt
    exact isOpen_regularLocus_of_attained hlc s hs
  have hP0 := separationPrime_ne_bot hlc hatt hatomic
  have hN := not_isNoetherianRing_separationLocalization_of_ne_bot hlc hatt hP0 hatomic
  have hC : conductor R ≠ ⊥ := fun h =>
    hN (isNoetherianRing_localization hlc.isAB5Star _ h _)
  exact isOpen_regularLocus_of_nonNoetherian hlc hC hN

/-- The right-handed formulation follows from commutativity. -/
theorem T_102062_right : P_124 R ∧ P_170.right R → P_141 R := by
  rintro ⟨h124, hlc⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ h124.1
  exact T_102062 ⟨h124, P_170.well_defined (RingEquiv.toOpposite R).symm hlc⟩

end DartLean
