module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_111.Def
public import DartLean.Slop.RingProperties.P_153.Def
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

namespace DartLean

namespace T_405

variable {A : Type*} [CommRing A]

/-- The "almost Dedekind" clause of `P_153`, spelled exactly as in
`DartLean.Slop.RingProperties.P_153.Def`. -/
abbrev AlmostDedekind (A : Type*) [CommRing A] : Prop :=
  ∃ hd : IsDomain A, have := hd
    IsField A ∨ ∀ (𝔪 : Ideal A) (hm : 𝔪.IsMaximal),
      have := hm.isPrime
      let : IsDomain (Localization.AtPrime 𝔪) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
      IsDiscreteValuationRing (Localization.AtPrime 𝔪)

/-- A Dedekind domain is almost Dedekind: either it is a field, or every maximal ideal is
nonzero and `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain` applies. -/
theorem almostDedekind_of_isDedekindDomain [IsDedekindDomain A] : AlmostDedekind A := by
  refine ⟨inferInstance, ?_⟩
  by_cases hf : IsField A
  · exact Or.inl hf
  · refine Or.inr fun 𝔪 hm => ?_
    have := hm.isPrime
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
      (Ring.ne_bot_of_isMaximal_of_not_isField hm hf) _

/-- Conversely, a Noetherian almost-Dedekind domain is a Dedekind domain.

Mathlib's `IsDedekindDomainDvr` asks for a DVR at every nonzero *prime*, which is more than
"almost Dedekind" supplies; but the two mathlib proofs that turn `IsDedekindDomainDvr` into
`IsDedekindDomain` (`IsDedekindDomainDvr.ring_dimensionLEOne` and
`IsDedekindDomainDvr.isIntegrallyClosed`) only ever localize at *maximal* ideals, so they are
replayed here from the weaker maximal-only hypothesis. -/
theorem isDedekindDomain_of_almostDedekind [IsNoetherianRing A] [IsDomain A]
    (hloc : ∀ (𝔪 : Ideal A) (hm : 𝔪.IsMaximal),
      have := hm.isPrime
      let : IsDomain (Localization.AtPrime 𝔪) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ 𝔪.primeCompl_le_nonZeroDivisors
      IsDiscreteValuationRing (Localization.AtPrime 𝔪)) :
    IsDedekindDomain A := by
  have hdim : Ring.DimensionLEOne A := by
    constructor
    intro p hp hpp
    rcases p.exists_le_maximal (Ideal.IsPrime.ne_top hpp) with ⟨q, hq, hpq⟩
    have := hq.isPrime
    have : IsDomain (Localization.AtPrime q) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ q.primeCompl_le_nonZeroDivisors
    let f := (IsLocalization.orderIsoOfPrime q.primeCompl (Localization.AtPrime q)).symm
    let P := f ⟨p, hpp, hpq.disjoint_compl_left⟩
    let Q := f ⟨q, hq.isPrime, Set.disjoint_left.mpr fun _ a => a⟩
    have hinj : Function.Injective (algebraMap A (Localization.AtPrime q)) :=
      IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors
    have hp1 : P.val ≠ ⊥ := fun x => hp ((p.map_eq_bot_iff_of_injective hinj).mp x)
    have hq1 : Q.val ≠ ⊥ :=
      fun x => (ne_bot_of_le_ne_bot hp hpq) ((q.map_eq_bot_iff_of_injective hinj).mp x)
    rcases (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime (Localization.AtPrime q)).mp
      (hloc q hq) with ⟨_, huq⟩
    rw [show p = q from Subtype.val_inj.mpr <| f.injective <|
      Subtype.val_inj.mp (huq.unique ⟨hp1, P.property⟩ ⟨hq1, Q.property⟩)]
    exact hq
  have hic : IsIntegrallyClosed A :=
    IsIntegrallyClosed.of_localization_maximal fun p hp0 hpm ↦
      have := hpm.isPrime
      have : IsDomain (Localization.AtPrime p) :=
        IsLocalization.isDomain_of_le_nonZeroDivisors _ p.primeCompl_le_nonZeroDivisors
      let ⟨_, _⟩ := (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime
        (Localization.AtPrime p)).mp (hloc p hpm)
      inferInstance
  exact (isDedekindDomain_iff A (FractionRing A)).mpr
    ⟨inferInstance, inferInstance, hdim,
      fun {_} hx => (isIntegrallyClosed_iff (FractionRing A)).mp hic hx⟩

/-- Full backward direction: Noetherian + almost Dedekind ⟹ Dedekind domain, splitting on the
`IsField` disjunct (a field is a PID, hence a Dedekind domain in Mathlib's convention). -/
theorem isDedekindDomain_of_noetherian_almostDedekind [IsNoetherianRing A]
    (h : AlmostDedekind A) : IsDedekindDomain A := by
  obtain ⟨hd, hcase⟩ := h
  have := hd
  rcases hcase with hf | hloc
  · let _ := hf.toField
    infer_instance
  · exact isDedekindDomain_of_almostDedekind hloc

end T_405

variable {R : Type*} [Ring R]

/-- DART `LOG_000405`: Dedekind domain ⟺ Noetherian (on the right) ∧ almost Dedekind domain.

DART's side code `3` ("on the right") on `PROP_000064` is this repo's `.right` directly (`.right
:= toPred Rᵐᵒᵖ`; see the corrected note in `T_417`'s docstring); since both `P_111` and `P_153` are
`commutative_only` properties, the ring is commutative anyway and the distinction is vacuous, so
`T_405` below just converts the left-handed core `T_405_mirror` across
`RingProperty.left_iff_right_of_isMulCommutative`.

Note DART's statement is slightly redundant as formalized: `P_153` ("almost Dedekind") already
carries `IsDomain`, and `P_111` ("Dedekind domain") already carries `IsNoetherianRing`. -/
theorem T_405_mirror : P_111 R ↔ P_64.left R ∧ P_153 R := by
  dsimp only [P_111, P_153, P_64, SymmetricRingProperty.coe_apply, RingProperty.left]
  constructor
  · rintro ⟨hcomm, hdd⟩
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
    refine ⟨inferInstance, hcomm, ?_⟩
    exact T_405.almostDedekind_of_isDedekindDomain
  · rintro ⟨hnoeth, hcomm, hae⟩
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
    refine ⟨hcomm, ?_⟩
    exact T_405.isDedekindDomain_of_noetherian_almostDedekind hae

@[dart_ring_theorem]
theorem T_405 : P_111 R ↔ P_64.right R ∧ P_153 R := by
  constructor
  · intro h
    obtain ⟨hcomm, hdd⟩ := h
    obtain ⟨h64, h153⟩ := T_405_mirror.mp ⟨hcomm, hdd⟩
    exact ⟨(RingProperty.left_iff_right_of_isMulCommutative hcomm).mp h64, h153⟩
  · rintro ⟨h64r, h153⟩
    obtain ⟨hcomm, hae⟩ := h153
    exact T_405_mirror.mpr
      ⟨(RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr h64r, hcomm, hae⟩

end DartLean
