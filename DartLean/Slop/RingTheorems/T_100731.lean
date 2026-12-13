module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.Divisibility.ChainRingBezout
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

universe u

open IsLocalRing RingTheory.Sequence
open scoped Pointwise

namespace DartLean

/-! # `T_100731` — a Noetherian valuation ring is a complete intersection

**Strengthened form** (`isCompleteIntersectionLocalRing_of_spanFinrank_le_one`): *a Noetherian
local ring of embedding dimension `μ(𝔪) ≤ 1` is a complete intersection.*

**Proof.**  By the Cohen structure theorem (`exist_isRegularLocalRing_surjective_adicCompletion_ker_le`)
`R̂ = S ⧸ I` with `S` regular local and `I ⊆ 𝔪_S²`, so `μ(𝔪_S) = μ(𝔪_R̂) = μ(𝔪_R) ≤ 1`.  `S` is a
Noetherian local domain with principal maximal ideal, hence a PID (a field or a DVR;
`tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain`).  So `I = (g)`: if `g = 0`, `R̂ = S` (empty
regular sequence); otherwise `g` is a nonzero nonunit of a domain, a one-term regular sequence.
Either way `R` is a complete intersection (`isCompleteIntersectionLocalRing_iff`).

A nontrivial valuation ring (`PreValuationRing`, zero-divisors allowed) is local and Bézout
(`isBezout_of_preValuationRing`); if it is Noetherian its maximal ideal is finitely generated, hence
principal, so `μ(𝔪) ≤ 1`.  Only left Noetherianity is used (the ring is commutative anyway).
`Nontrivial R` is DaRT's standing assumption (the zero ring is a valuation ring but not local).

**Citation.**  Matsumura, *Commutative Ring Theory*, Thm. 21.2 and Bruns–Herzog,
*Cohen–Macaulay Rings*, Thm. 2.3.3 characterize complete intersections, from which this follows via
Cohen's structure theorem, but neither states the rule; no published source is known
(`citation: []`).
-/

namespace EmbDimOneCI

/-- **A Noetherian local ring of embedding dimension at most one is a complete intersection.** -/
theorem isCompleteIntersectionLocalRing_of_spanFinrank_le_one {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hμ : (maximalIdeal R).spanFinrank ≤ 1) :
    IsCompleteIntersectionLocalRing R := by
  obtain ⟨S, _, hS, f, hsurj, hker⟩ := exist_isRegularLocalRing_surjective_adicCompletion_ker_le R
  have hμS : (maximalIdeal S).spanFinrank ≤ 1 := by
    rw [← spanFinrank_eq_of_surjective_of_ker_le f hsurj hker,
      AdicCompletion.spanFinrank_maximalIdeal_eq]
    exact hμ
  have : IsDomain S := isDomain_of_isRegularLocalRing S
  have hprin : (maximalIdeal S).IsPrincipal := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hμS with h | h
    · rw [Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal S).fg_of_isNoetherianRing] at h
      rw [h]
      infer_instance
    · exact ((Submodule.spanFinrank_eq_one_iff _).mp h).1
  have : IsPrincipalIdealRing S :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := S)).out 5 1).mp hprin
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (RingHom.ker f)).principal
  rw [isCompleteIntersectionLocalRing_iff]
  by_cases hg0 : g = 0
  · refine ⟨S, inferInstance, hS, f, [], hsurj, ?_, ?_⟩
    · rw [Ideal.ofList_nil, hg, hg0]
      exact Ideal.span_singleton_eq_bot.mpr rfl
    · rw [RingTheory.Sequence.isRegular_iff]
      refine ⟨IsWeaklyRegular.nil _ _, ?_⟩
      rw [Ideal.ofList_nil, Submodule.bot_smul]
      exact top_ne_bot
  · have hgu : ¬ IsUnit g := by
      intro hu
      have htop : RingHom.ker f = ⊤ := by
        rw [hg]
        exact Ideal.span_singleton_eq_top.mpr hu
      exact RingHom.ker_ne_top f htop
    refine ⟨S, inferInstance, hS, f, [g], hsurj, by rw [Ideal.ofList_singleton]; exact hg, ?_⟩
    rw [isRegular_cons_iff]
    refine ⟨IsSMulRegular.of_ne_zero hg0, ?_⟩
    rw [RingTheory.Sequence.isRegular_iff]
    refine ⟨IsWeaklyRegular.nil _ _, ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    have hne : g • (⊤ : Submodule S S) ≠ ⊤ := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, Ne,
        Ideal.span_singleton_eq_top]
      exact hgu
    have : Nontrivial (QuotSMulTop g S) := Submodule.Quotient.nontrivial_iff.mpr hne
    exact top_ne_bot

/-- In a Noetherian `PreValuationRing` the maximal ideal is principal, so `μ(𝔪) ≤ 1`. -/
theorem spanFinrank_maximalIdeal_le_one {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [PreValuationRing R] : (maximalIdeal R).spanFinrank ≤ 1 := by
  have : IsBezout R := isBezout_of_preValuationRing
  obtain ⟨t, ht⟩ :=
    (IsBezout.isPrincipal_of_FG _ (maximalIdeal R).fg_of_isNoetherianRing).principal
  rw [ht]
  calc (Ideal.span {t}).spanFinrank ≤ ({t} : Set R).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton t)
    _ = 1 := Set.ncard_singleton t

end EmbDimOneCI

variable {R : Type u} [Ring R]

/-- **T_100731**, strengthened: a nontrivial left Noetherian valuation ring (`P_173`) is a local
complete intersection (`P_129`). -/
theorem T_100731_left [Nontrivial R] (hval : P_173 R) (hN : P_64.left R) : P_129 R := by
  obtain ⟨hcomm, hval⟩ := hval
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsLocalRing R := ValuationRing.isLocalRing R
  have : IsNoetherianRing R := hN
  exact ⟨hcomm, EmbDimOneCI.isCompleteIntersectionLocalRing_of_spanFinrank_le_one
    EmbDimOneCI.spanFinrank_maximalIdeal_le_one⟩

/-- **T_100731** (`T_100731/LOG.yaml`, `0:173 ∧ 1:64 ⟹ 0:129`): *ring is valuation ring AND ring
is Noetherian on the left and right ===> ring is local complete intersection.*  `Nontrivial R` is
DaRT's standing assumption. -/
@[dart_ring_theorem]
theorem T_100731 [Nontrivial R] : P_173 R ∧ P_64.left R ∧ P_64.right R → P_129 R :=
  fun ⟨hval, hN, _⟩ => T_100731_left hval hN

end DartLean
