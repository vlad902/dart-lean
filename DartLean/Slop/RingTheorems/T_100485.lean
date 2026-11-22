module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

namespace T100485

open UCPrufer ExcellenceRulesBasic

/-- `LocallyChain q` from a valuation-ring localization, without assuming `R` is a domain
(compare `UCPrufer.locallyChain_of_valuationRing`). -/
theorem locallyChain_of_valuationRing' {R : Type u} [CommRing R] (q : Ideal R) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] [ValuationRing (Localization.AtPrime q)] :
    LocallyChain q := by
  intro a b
  have key : ∀ x y : R, ∀ c : Localization.AtPrime q,
      algebraMap R _ x * c = algebraMap R _ y → ∃ s ∉ q, ∃ d : R, s * y = d * x := by
    intro x y c hc
    obtain ⟨⟨d, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    dsimp only at hc
    have h2 : algebraMap R (Localization.AtPrime q) (x * d) =
        algebraMap R (Localization.AtPrime q) (y * t) := by
      rw [map_mul (algebraMap R (Localization.AtPrime q)) y, ← hc, mul_assoc,
        IsLocalization.mk'_spec, map_mul]
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h2
    exact ⟨u * t, q.primeCompl.mul_mem u.property t.property, u * d, by linear_combination -hu⟩
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap R (Localization.AtPrime q) a)
    (algebraMap R (Localization.AtPrime q) b)
  · obtain ⟨s, hs, d, h⟩ := key a b c hc
    exact ⟨s, hs, d, Or.inr h⟩
  · obtain ⟨s, hs, d, h⟩ := key b a c hc
    exact ⟨s, hs, d, Or.inl h⟩

/-- **A commutative hereditary ring is universally catenary.** Every `R_q` is a local PID
(`isPrincipalIdealRing_of_isLocalRing_of_hereditary`, `hereditary_localization`), hence a valuation
ring of dimension `≤ 1`; so `R` has dimension `≤ 1` and is locally a chain ring, and
`UCPrufer.isUniversallyCatenaryRing_of_locallyChain` applies. -/
theorem isUniversallyCatenaryRing_of_hereditary {R : Type u} [CommRing R]
    (h : ∀ I : Ideal R, Module.Projective R I) : IsUniversallyCatenaryRing R := by
  have hloc : ∀ (q : Ideal R) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsPrincipalIdealRing (Localization.AtPrime q) :=
    fun q _ => isPrincipalIdealRing_of_isLocalRing_of_hereditary (hereditary_localization h q)
  have hdim1 : Ring.KrullDimLE 1 R :=
    Ring.krullDimLE_of_isLocalization_maximal (fun P _ => Localization.AtPrime P) fun P hP => by
      obtain ⟨_, _⟩ := hloc P
      infer_instance
  have hdim : ringKrullDim R < ⊤ :=
    (Ring.krullDimLE_iff.mp hdim1).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  refine isUniversallyCatenaryRing_of_locallyChain hdim fun q _ => ?_
  obtain ⟨_, _⟩ := hloc q
  exact locallyChain_of_valuationRing' q

end T100485

/-- **T_100485** (not a DaRT `LOG` id; the proposed row is `T_100485/LOG.yaml`): *"ring is
commutative AND ring is hereditary on the left `===>` ring is universally catenary."*

**No published source (`citation: []`).** We found no reference stating the rule. The sketch (each `R_p` is a DVR or a field, hence Noetherian CM; Matsumura, *Commutative Ring
Theory*, Thm 17.9) does not literally apply, since `R` itself need not be Noetherian and
Matsumura's universal catenarity is a Noetherian notion; A. Bouvier, D. E. Dobbs, M. Fontana,
*Universally catenarian integral domains*, Adv. Math. 72 (1988), the source of `T_100386`, covers
only domains (where a hereditary ring is Dedekind).

**Proof here.** Each `R_p` is a local PID (no Kaplansky needed:
`ExcellenceRulesBasic.isPrincipal_of_isLocalRing_of_hereditary`), so `R` has Krull dimension
`≤ 1` and is locally a chain ring, and `UCPrufer.isUniversallyCatenaryRing_of_locallyChain`
(finite dimension + locally chain ⟹ universally catenary, proved in this repo by a
transcendence-degree grading and Zariski's Main Theorem) applies. `R` need not be a domain.

**Strengthening.** The original row has hereditary on both sides; one side suffices. -/
@[dart_ring_theorem]
theorem T_100485 {R : Type u} [Ring R] (h : P_1 R ∧ P_70.left R) : P_132 R := by
  obtain ⟨hc, hher⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc', T100485.isUniversallyCatenaryRing_of_hereditary hher⟩

end DartLean
