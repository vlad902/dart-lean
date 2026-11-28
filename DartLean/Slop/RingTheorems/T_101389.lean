module

public import DartLean.Slop.RingTheorems.T_101389.Regularity
public import DartLean.Slop.RingTheorems.T_101390.Quotient
public import DartLean.Slop.RingTheorems.T_101343.QSetup
public import DartLean.Slop.RingProperties.P_89.Meta
public import DartLean.Slop.Localization.GoldieQuotient

@[expose] public section

/-! # Goldie symmetry for semiperfect FPF rings

A semiperfect one-sided FPF ring has finite uniform dimension on that side. ACC on
same-side annihilators makes the corresponding singular ideal nilpotent. Any map
between the injective hulls of the principal indecomposables that kills the copy of
the source principal indecomposable is zero. This follows from Page's splitting
argument and nilness alone, and forces one-sided regularity to be two-sided.

The classical quotient is then quasi-Frobenius, on which both annihilator chain
conditions and both finite uniform dimension conditions hold. The necessary
conditions descend to the ring. Conversely, ACC on the side opposite FPF suffices
for the quasi-Frobenius quotient and hence for ACC on the FPF side.

The proof uses Page's semiperfect FPF splitting (*Semiperfect FPF rings*, 1983,
Theorem 2.1) and Faticoni's quotient-ring methods (*Localization in finite
dimensional FPF rings*, 1988, Theorem 4.3 and Corollary 4.7). Faticoni's 1987
note in proof adds equality of the regularity sets as a hypothesis. The nil
singular ideal criterion and the forward implication are proved here.
-/

namespace DartLean

open OreLocalization MulOpposite

universe u

section Ore

variable {B : Type u} [Ring B] [OreSet (nonZeroDivisors B)]

/-- Finite left uniform dimension descends from a classical left quotient ring. -/
private theorem P_85_of_leftOreLocalization
    (h : P_85.left (OreLocalization (nonZeroDivisors B) B)) : P_85.left B := by
  rintro ⟨f, hne, hind⟩
  let F := fun i => GoldieQuotient.extend (f i)
  have hmono {I J : Ideal B} (hIJ : I ≤ J) :
      GoldieQuotient.extend I ≤ GoldieQuotient.extend J := by
    rintro q ⟨s, a, ha, hq⟩
    exact ⟨s, a, hIJ ha, hq⟩
  refine h ⟨F, fun i hFi => hne i (eq_bot_iff.mpr fun a ha => ?_), ?_⟩
  · have h : GoldieQuotient.ι a ∈ F i := GoldieQuotient.ι_mem_extend ha
    rw [hFi, Submodule.mem_bot] at h
    exact (Submodule.mem_bot B).mpr (GoldieQuotient.ι_injective (h.trans (map_zero _).symm))
  rw [iSupIndep_def] at hind ⊢
  intro i
  have hFi : (⨆ j, ⨆ (_ : j ≠ i), F j) ≤
      GoldieQuotient.extend (⨆ j, ⨆ (_ : j ≠ i), f j) :=
    iSup_le fun j => iSup_le fun hj => hmono (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  refine (Submodule.disjoint_def.mpr ?_).mono_right hFi
  rintro q ⟨s, a, ha, hs⟩ ⟨t, b, hb, ht⟩
  let c := oreDenom (s : B) t
  let d := oreNum (s : B) t
  have hcd : (c : B) * s = d * t := ore_eq (s : B) t
  have he : (c : B) * a = d * b := GoldieQuotient.ι_injective (by
    rw [map_mul, map_mul, ← hs, ← ht, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hcd])
  have hcb : d * b ∈ ⨆ j, ⨆ (_ : j ≠ i), f j :=
    (⨆ j, ⨆ (_ : j ≠ i), f j).smul_mem d hb
  have hca := (Submodule.disjoint_def.mp (hind i)) ((c : B) * a)
    ((f i).smul_mem (c : B) ha) (he.symm ▸ hcb)
  have ha0 : a = 0 := (mem_nonZeroDivisors_iff.mp c.property).1 a hca
  exact (GoldieQuotient.isUnit_ι s).mul_left_cancel (by rw [hs, ha0, map_zero, mul_zero])

end Ore

variable {R : Type u} [Ring R]

private theorem goldie_right_of_acc_left (h25 : P_25 R) (h79 : P_79.{u}.left R)
    (h89 : P_89.left R) : P_86.right R := by
  have h85 := InjectivityRules.P_85_left_of_semiperfect_fpf h25 h79
  have hnil : IsNilpotent (DartLean.singularIdeal R).asIdeal :=
    isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset h89)
      (fun _ ha r => (DartLean.singularIdeal R).asIdeal.mul_mem_right r ha)
      (fun _ ha => mem_singularIdeal.mp ha)
  obtain ⟨n, hn⟩ := hnil
  have hr : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R :=
    fun _ => SemiperfectFPFRegularity.mem_nonZeroDivisors_of_singular_nil h25 h79 (by
      intro x hx
      have hpow := Ideal.pow_mem_pow (TwoSidedIdeal.mem_asIdeal.mpr hx) n
      rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
      exact ⟨n, hpow⟩)
  have h89r := FPFRegularity.P_89_right_of_regular h79 h85 h89 hr
  obtain ⟨inst⟩ := FPFOre.P_94_right_of_P_79_left h79 h85 h89r
  let _ := inst
  have : IsArtinianRing (QF101343.QuotRing R)ᵐᵒᵖ :=
    QF101343.isArtinianRing_op_quotRing h79 h85 h89r
  have : IsArtinianRing (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ) :=
    (RingEquiv.opOp (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)).symm.isArtinianRing
  exact T_116.mpr ⟨h89r, P_85_of_leftOreLocalization
    GoldieQuotient.hasFiniteUniformDimension_of_isNoetherianRing⟩

private theorem acc_left_of_goldie_right (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h86 : P_86.right R) : P_89.left R := by
  have h89 := (T_116.mp h86).1
  obtain ⟨inst⟩ := FPFOre.P_94_right_of_P_79_left h79 h85 h89
  let _ := inst
  have : IsArtinianRing (QF101343.QuotRing R) := QF101343.isArtinianRing_quotRing h79 h85 h89
  let φ := FaticoniQF.ιQ (R := R)
  have he := RingEquiv.ofLeftInverse (Function.leftInverse_invFun
    (f := φ) FaticoniQF.isRightQuot_ιQ.inj)
  exact P_89.well_defined he.symm (MP_3_P_89 φ.range
    (DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance))

/-- In a semiperfect left FPF ring, left ACC on annihilators is equivalent to right Goldie. -/
theorem T_101389_mirror : P_25 R ∧ P_79.{u}.left R ∧ P_89.left R ↔
    P_25 R ∧ P_79.{u}.left R ∧ P_86.right R :=
  ⟨fun ⟨h25, h79, h89⟩ => ⟨h25, h79, goldie_right_of_acc_left h25 h79 h89⟩,
   fun ⟨h25, h79, h86⟩ => ⟨h25, h79, acc_left_of_goldie_right h79
    (InjectivityRules.P_85_left_of_semiperfect_fpf h25 h79) h86⟩⟩

/-- In a semiperfect right FPF ring, right ACC on annihilators is equivalent to left Goldie. -/
@[dart_ring_theorem]
theorem T_101389 : P_25 R ∧ P_79.{u}.right R ∧ P_89.right R ↔
    P_25 R ∧ P_79.{u}.right R ∧ P_86.left R := by
  have h25 : P_25 R ↔ P_25 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P_25
  have h86 : P_86.left R ↔ P_86.right Rᵐᵒᵖ := RingProperty.left_iff_right_op R
  simpa only [← h25, ← h86] using (T_101389_mirror (R := Rᵐᵒᵖ))

end DartLean
