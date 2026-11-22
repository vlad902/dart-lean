module

public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.RingProperties.P_153.Def
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

namespace T100386

open UCPrufer

variable {R : Type u} [CommRing R] [IsDomain R]

/-- The DVR clause of `P_153`, spelled exactly as there. -/
abbrev DVRClause (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ (𝔪 : Ideal R) (hm : 𝔪.IsMaximal),
    letI := hm.isPrime
    let : IsDomain (Localization.AtPrime 𝔪) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
    IsDiscreteValuationRing (Localization.AtPrime 𝔪)

omit [IsDomain R] in
/-- In a field every element divides every other one. -/
theorem locallyChain_of_isField (hF : IsField R) (q : Ideal R) [q.IsPrime] : LocallyChain q := by
  intro a b
  by_cases ha : a = 0
  · exact ⟨1, one_notMem q, 0, Or.inl (by simp [ha])⟩
  · obtain ⟨a', ha'⟩ := hF.mul_inv_cancel ha
    exact ⟨1, one_notMem q, b * a', Or.inr (by linear_combination -b * ha')⟩

/-- An almost Dedekind domain localizes to chain rings at every prime. -/
theorem locallyChain_of_dvr (h : DVRClause R) (q : Ideal R) [q.IsPrime] : LocallyChain q := by
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q (Ideal.IsPrime.ne_top ‹_›)
  have := hm.isPrime
  have : IsDiscreteValuationRing (Localization.AtPrime m) := h m hm
  exact (locallyChain_of_valuationRing m).mono hqm

/-- Every localization of an almost Dedekind domain at a prime is regular (a field or a DVR). -/
theorem isRegularLocalRing_of_dvr (h : DVRClause R) (q : Ideal R) [hq : q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  by_cases hq0 : q = ⊥
  · subst hq0
    exact ExcellenceRulesBasic.isRegularLocalRing_localization_bot R
  · have : Ring.KrullDimLE 1 R := AlmostDedekindDim.krullDimLE_one_of_forall_dvr h
    have hm : q.IsMaximal := hq.isMaximal_of_ne_bot hq0
    have : IsDomain (Localization.AtPrime q) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ q.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing (Localization.AtPrime q) := h q hm
    infer_instance

end T100386

open T100386 UCPrufer

/-- **T_100386** (not a DaRT `LOG` id; the proposed row is `T_100386/LOG.yaml`): *"ring is almost
Dedekind domain `===>` ring is J-1 AND ring is universally catenary."*

**Source.** A. Bouvier, D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*,
Adv. Math. 72 (1988) 211–238, Corollary 6.4 (valuative dimension `1` ⟹ universally catenarian)
and Theorem 6.2, (4) ⟹ (1); for J-1, every localization of an almost Dedekind domain is a field
or a DVR, so the regular locus is all of `Spec R`.

**Proof here.** Not via BDF's star/altitude-formula machinery: `UCPrufer.isUniversallyCatenaryRing_of_locallyChain`
(`DartLean/Slop/Dimension/UniversallyCatenaryPrufer.lean`) proves that *every* finite-dimensional ring whose
localizations at primes are chain rings is universally catenary, using a height/transcendence
degree grading and Mathlib's Zariski Main Theorem.  The statement is exactly the entry. -/
@[dart_ring_theorem]
theorem T_100386 {R : Type u} [Ring R] (h : P_153 R) : P_141 R ∧ P_132 R := by
  obtain ⟨hc, hd, hp⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hval : ∀ q : Ideal R, q.IsPrime → LocallyChain q := fun q _ =>
    hp.elim (fun hF => locallyChain_of_isField hF q) (fun h => locallyChain_of_dvr h q)
  have hdim : ringKrullDim R < ⊤ := by
    rcases hp with hF | hloc
    · let := hF.toField
      rw [ringKrullDim_eq_zero_of_field]
      exact WithBot.coe_lt_coe.mpr (by decide)
    · have : Ring.KrullDimLE 1 R := AlmostDedekindDim.krullDimLE_one_of_forall_dvr hloc
      exact (Ring.krullDimLE_iff.mp this).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  refine ⟨⟨hc, ExcellenceRulesBasic.isOpen_regularLocus_of_forall R fun q hq => ?_⟩,
    ⟨hc, isUniversallyCatenaryRing_of_locallyChain hdim hval⟩⟩
  rcases hp with hF | hloc
  · have hq0 : q = ⊥ := by
      let := hF.toField
      exact (Ideal.eq_bot_or_top q).resolve_right hq.ne_top
    subst hq0
    exact ExcellenceRulesBasic.isRegularLocalRing_localization_bot R
  · exact isRegularLocalRing_of_dvr hloc q

end DartLean
