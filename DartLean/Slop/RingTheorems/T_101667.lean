module

public import DartLean.Slop.Excellence.JapaneseCoherence
public import DartLean.Slop.Modules.CoherentRules
public import DartLean.Slop.Products.PiSpectrum
public import DartLean.Slop.RingProperties.P_118.Meta
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingTheorems.T_326
public import DartLean.Slop.ChainConditions.UniformDimension

@[expose] public section

/-! # Normal universally Japanese rings of finite uniform dimension are coherent

A reduced commutative ring of finite uniform dimension has ACC on annihilators.
Normality then gives a finite decomposition into normal domains, each still universally
Japanese. For a finite row over such a domain, the normalization of a quadratic
finite-type chart detects and finitely generates its relation module.

No published source is known. The quadratic chart supplies the required relation modules. -/

namespace DartLean

open TauCeti.Ring

universe u

private theorem japanese_coherence_left {R : Type u} [CommRing R] [Nontrivial R]
    (hn : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (hj : IsUniversallyJapanese R) (hf : P_85.left R) :
    P_87.left R := by
  classical
  have hloc (m : Ideal R) [m.IsMaximal] : IsDomain (Localization.AtPrime m) := (hn m).1
  let : IsReduced R := CoherentRules.isReduced_of_forall_isDomain hloc
  have hwf := wellFoundedGT_leftAnnihilator_of_isLeftNonsingular hf
    (isLeftNonsingular_of_isReduced (R := R) inferInstance)
  have hfin := CoherentRules.finite_minimalPrimes_of_acc hloc hwf
  obtain ⟨φ, _⟩ := CoherentRules.exists_ringEquiv_pi hloc hfin
  let F (i : minimalPrimes R) := R ⧸ (i : Ideal R)
  have : Finite (minimalPrimes R) := hfin.to_subtype
  have := CoherentRules.nonempty_minimalPrimes (R := R)
  have hnormal : P_118 (∀ i, F i) := P_118.well_defined φ ⟨inferInstance, hn⟩
  have hfac (j : minimalPrimes R) : P_87.left (F j) := by
    let : (j : Ideal R).IsPrime := j.property.1.1
    let : Algebra (∀ i, F i) (F j) := PiSpec.algEval F j
    let M := Submonoid.powers (PiSpec.idem F j)
    let : IsLocalization M (F j) := PiSpec.isLocalizationAway_eval F j
    let e : Localization M ≃+* F j := (IsLocalization.algEquiv M (Localization M) (F j)).toRingEquiv
    have : Nontrivial (Localization M) := e.symm.injective.nontrivial
    have hnormal' : P_118 (F j) := P_118.well_defined e (MP_9_P_118 M
      hnormal)
    have hdom : P_8 (F j) := inferInstanceAs (IsDomain (F j))
    obtain ⟨_, _, hi⟩ := T_326.mpr ⟨hdom, hnormal'⟩
    let : IsIntegrallyClosed (F j) := hi
    let : IsUniversallyJapanese (F j) := IsUniversallyJapanese.of_finiteType R (F j)
    exact (P_87_iff (F j)).mp JapaneseCoherence.isCoherentRing
  exact P_87.well_defined φ.symm (MP_5_P_87 F hfac)

variable {R : Type u} [Ring R] [Nontrivial R]

/-- Normal universally Japanese rings of finite left uniform dimension are coherent on both sides. -/
@[dart_ring_theorem]
theorem T_101667 :
    P_118 R ∧ P_139 R ∧ P_85.left R → P_87.left R ∧ P_87.right R := by
  rintro ⟨⟨hc, hn⟩, hj, hf⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have hl := japanese_coherence_left hn ((P_139_iff R).mp hj) hf
  exact ⟨hl, P_87.well_defined (RingEquiv.toOpposite R) hl⟩

/-- The opposite-ring version of `T_101667`. -/
theorem T_101667_mirror :
    P_118 R ∧ P_139 R ∧ P_85.right R → P_87.right R ∧ P_87.left R := by
  rintro ⟨hn, hj, hf⟩
  have h := T_101667 (R := Rᵐᵒᵖ) ⟨P_118.symmetric hn, P_139.symmetric hj, hf⟩
  exact ⟨h.1, P_87.well_defined (RingEquiv.opOp R).symm h.2⟩

end DartLean
