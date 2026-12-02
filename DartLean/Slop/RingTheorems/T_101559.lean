module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Completion.SelfInjectivePrincipalAdic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

@[expose] public section

/-! # A commutative local self-injective ACCP ring is J-0 exactly when it is a field -/

namespace DartLean

open IsLocalRing PrimeSpectrum

universe u

private theorem isField_of_selfInjective_domain (R : Type u) [CommRing R] [IsDomain R]
    (h : Module.Injective R R) : IsField R :=
  ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun hx =>
    (isUnit_of_forall_mul_eq_zero h
      (fun _ hz => (mul_eq_zero.mp hz).resolve_left hx)).exists_right_inv⟩

private theorem exists_notMem_regularLocus_in_basicOpen {A : Type u} [CommRing A] [IsLocalRing A]
    (h : Module.Injective A A) (hacc : P_88.left A) (hnf : ¬ IsField A)
    {a : A} (hna : ¬ IsNilpotent a) :
    ∃ p : PrimeSpectrum A, p ∈ basicOpen a ∧ p ∉ regularLocus A := by
  by_cases ha : IsUnit a
  · refine ⟨closedPoint A, notMem_maximalIdeal.mpr ha, ?_⟩
    intro hr
    have hr' : IsRegularLocalRing (Localization.AtPrime (maximalIdeal A)) := hr
    have e : A ≃+* Localization.AtPrime (maximalIdeal A) :=
      (IsLocalization.atUnits A (maximalIdeal A).primeCompl
        (fun _ ht => notMem_maximalIdeal.mp ht)).toRingEquiv
    have : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv e.symm
    exact hnf (isField_of_selfInjective_domain A h)
  obtain ⟨z, hz, hzpow⟩ := LocalACCP.exists_sqZero_forall_pow_mul_ne_zero h hacc ha hna
  let I : Ideal A := LinearMap.ker (LinearMap.lsmul A A z)
  have hd : Disjoint (I : Set A) (Submonoid.powers a : Set A) := Set.disjoint_left.mpr <| by
    rintro _ ht ⟨n, rfl⟩
    change z * a ^ n = 0 at ht
    exact hzpow n (by simpa only [mul_comm (a ^ n) z] using ht)
  obtain ⟨P, hP, hIP, hdisj⟩ := I.exists_le_prime_disjoint _ hd
  refine ⟨⟨P, hP⟩, fun hPa => Set.disjoint_left.mp hdisj hPa (Submonoid.mem_powers a), ?_⟩
  intro hr
  have hr' : IsRegularLocalRing (Localization.AtPrime P) := hr
  let g := algebraMap A (Localization.AtPrime P)
  have hgz : g z = 0 := by
    have hz' : g z * g z = 0 := by rw [← map_mul, hz, map_zero]
    exact (mul_eq_zero.mp hz').elim id id
  obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ z).mp hgz
  exact b.property (hIP (by change z * (b : A) = 0; rw [mul_comm, hb]))

variable {R : Type u} [Ring R]

/-- Every nonempty basic open contains a singular point if the ring is not a field. For a basic
open defined by a nonunit, a Baire argument in the corresponding adic topology supplies a
square-zero element surviving localization. A field supplies all the hypotheses in the reverse
direction. No exact published statement was found. -/
@[dart_ring_theorem]
theorem T_101559 : P_23 R ∧ P_80.left R ∧ P_88.left R ∧ P_142 R ↔ P_54 R := by
  constructor
  · rintro ⟨hl, hi, ha, hc, U, hU, ⟨p, hp⟩, hreg⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have : IsLocalRing R := hl
    by_contra hn
    obtain ⟨_, ⟨a, rfl⟩, hpa, haU⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
    have hna : ¬ IsNilpotent a := by
      intro hnil
      have hempty := (basicOpen_eq_bot_iff a).mpr hnil
      change p ∈ (basicOpen a : Set (PrimeSpectrum R)) at hpa
      rw [hempty] at hpa
      exact hpa
    obtain ⟨q, hqa, hq⟩ := exists_notMem_regularLocus_in_basicOpen hi ha hn hna
    exact hq (hreg (haU hqa))
  · intro hf
    have hf' : IsField R := hf
    let : Field R := hf'.toField
    have hc : IsMulCommutative R := inferInstance
    have hSI : Module.Injective R R := Module.Baer.injective (fun I f => by
      rcases eq_bot_or_eq_top I with rfl | rfl
      · refine ⟨0, fun x hx => ?_⟩
        obtain rfl : x = 0 := hx
        change (0 : R) = f 0
        rw [map_zero]
      · exact ⟨f.comp ((Submodule.topEquiv (R := R) (M := R)).symm : R →ₗ[R] (⊤ : Ideal R)),
          fun _ _ => rfl⟩)
    refine ⟨inferInstanceAs (IsLocalRing R), hSI,
      Ideal.setOfPred_isPrincipal_wellFoundedOn_gt, hc, Set.univ, isOpen_univ,
      ⟨closedPoint R, Set.mem_univ _⟩, ?_⟩
    intro p _
    change IsRegularLocalRing (Localization.AtPrime p.asIdeal)
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.atUnits R p.asIdeal.primeCompl (S := Localization.AtPrime p.asIdeal)
        fun x hx => (show x ≠ 0 from fun hz => hx (hz ▸ p.asIdeal.zero_mem)).isUnit).toRingEquiv

/-- The opposite-ring form, by commutativity. -/
theorem T_101559_right : P_23 R ∧ P_80.right R ∧ P_88.right R ∧ P_142 R ↔ P_54 R := by
  constructor
  · rintro ⟨hl, hi, ha, hj⟩
    exact T_101559.mp ⟨hl, (RingProperty.left_iff_right_of_isMulCommutative hj.1).mpr hi,
      (RingProperty.left_iff_right_of_isMulCommutative hj.1).mpr ha, hj⟩
  · intro hf
    obtain ⟨hl, hi, ha, hj⟩ := T_101559.mpr hf
    exact ⟨hl, (RingProperty.left_iff_right_of_isMulCommutative hj.1).mp hi,
      (RingProperty.left_iff_right_of_isMulCommutative hj.1).mp ha, hj⟩

end DartLean
