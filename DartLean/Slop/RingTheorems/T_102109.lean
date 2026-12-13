module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingTheorems.T_102109.ValuationResidue
public import DartLean.Slop.Valuation.NormalGoldmanValuation
public import DartLean.Slop.Dimension.IntegralValuationUC

@[expose] public section

/-! # Jacobson almost maximal rings are universally catenary

Minimal-prime quotients are Jacobson almost maximal domains, and Brandal's
Theorem 2.9 makes them locally almost maximal and h-local. Jacobson h-local
domains have dimension at most one. For each nonfield local coefficient
domain, an algebraic residue extension at every centered valuation gives
the dimension inequality in finite-type algebras and universal catenarity.

The local valuation argument uses truncations of a dominating valuation and
linear compactness of the nonzero quotients. If there is a gap below the unit
value, the closure in the completed valuation ring is Noetherian and the
principal ideal theorem excludes a transcendental residue. In the dense case,
linear compactness bounds scalar indices from above while a transcendental residue
forces quadratic growth. The dimension-one criterion is Bouvier, Dobbs and Fontana, *Universally catenarian integral domains*,
Corollary 6.3. Brandal's result is from *Almost maximal integral domains and
finitely generated modules*, Theorem 2.9.
-/

namespace DartLean

open IsLocalRing CompactCatenary

universe u

private theorem uc_of_almost_maximal_local {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [Ring.DimensionLEOne A]
    (hq : ∀ J : Ideal A, J ≠ ⊥ → IsLinearlyCompact (A ⧸ J) (A ⧸ J)) :
    IsUniversallyCatenaryRing A := by
  by_cases hn : IsNoetherianRing A
  · exact isUniversallyCatenaryRing_of_krullDimLE_one A
  have hm : maximalIdeal A ≠ ⊥ := by
    intro h
    let : Field A := (isField_iff_maximalIdeal_eq.mpr h).toField
    exact hn inferInstance
  by_cases hnml : IsIntegrallyClosed A
  · let : IsIntegrallyClosed A := hnml
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    have hI : Ideal.span {a} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha0
    have hU := NormalGoldman.hasFiniteUniformDimension_of_isLinearlyCompact
      (isLinearlyCompact_of_surjective_algebraMap Ideal.Quotient.mk_surjective (hq _ hI))
    let : ValuationRing A := NormalGoldman.valuationRing_of_hasFiniteUniformDimension (K := FractionRing A)
      a ha0 (fun x => by
        obtain ⟨n, b, hb⟩ := exists_mul_pow_mem_base (FractionRing A) a ha x
        exact ⟨n, b, hb.symm⟩) hU
    have hdim : ringKrullDim A ≤ (1 : WithBot ℕ∞) :=
      (Ring.krullDimLE_iff).mp (inferInstance : Ring.KrullDimLE 1 A)
    have ht : (1 : WithBot ℕ∞) < ⊤ :=
      WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (n := 1))
    exact UCPrufer.isUniversallyCatenaryRing_of_locallyChain
      (hdim.trans_lt ht) fun p _ => IntegralValuationUC.locallyChain_of_valuationRing' p
  have hres : HasAlgebraicValuationResidues A := by
    by_cases hab : IsAB5Star A A
    · exact hasAlgebraicValuationResidues_of_isAB5Star A hab hm
    refine algebraicValuationResidues_of_archimedean hm ?_
    intro W f hcompat hwarch hwcenter
    by_cases hgap : ∃ c : W.ValueGroup, 0 < c ∧ c < 1 ∧
        ∀ x ∈ maximalIdeal A, W.valuation (f x) ≤ c
    · obtain ⟨c, hc0, hc1, hgap'⟩ := hgap
      obtain ⟨a, ham, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
      exact ValuationCuts.integralResidue_of_gap f a hcompat hwcenter ha ham hc0 hc1 hgap' hq
    have hdense : ∀ c : W.ValueGroup, 0 < c → c < 1 →
        ∃ x ∈ maximalIdeal A, c < W.valuation (f x) := by
      intro c hc0 hc1
      by_contra! h
      exact hgap ⟨c, hc0, hc1, h⟩
    exact ValuationCuts.integralResidue_of_dense f hcompat hwcenter hm hdense hq
  exact uc_of_algebraicValuationResidues hres fun p hp =>
    or_iff_not_imp_left.mpr fun h => IsLocalRing.eq_maximalIdeal (hp.isMaximal h)

/-- Jacobson almost maximal rings are universally catenary. -/
@[dart_ring_theorem]
theorem T_102109 {R : Type u} [Ring R] : P_125 R ∧ P_174 R → P_132 R := by
  rintro ⟨⟨hc, hJ⟩, ⟨_, hq⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsJacobsonRing R := hJ
  refine ⟨hc, ?_⟩
  by_cases hdom : IsDomain R
  · exact uc_of_jacobson_of_local_cases (fun _ _ _ _ _ => uc_of_almost_maximal_local) hq
  · refine isUniversallyCatenaryRing_of_forall_minimalPrimes fun p hp => ?_
    let : p.IsPrime := hp.1.1
    let A := R ⧸ p
    have hp0 : p ≠ ⊥ := by
      intro h
      subst p
      exact hdom ((RingEquiv.quotientBot R).isDomain_iff.mp inferInstance)
    have hLC : IsLinearlyCompact A A :=
      (p170_left_iff_isLinearlyCompact _).mp (hq p hp0).2
    let : IsLocalRing A := isLocalRing_of_isLinearlyCompact hLC
    have hm : maximalIdeal A = ⊥ := by
      have h := IsJacobsonRing.out (R := A) inferInstance (Ideal.isPrime_bot (α := A)).isRadical
      rwa [Ideal.jacobson_bot, ringJacobson_eq_maximalIdeal] at h
    let : Field A := (isField_iff_maximalIdeal_eq.mpr hm).toField
    exact isUniversallyCatenaryRing_of_field A

end DartLean
