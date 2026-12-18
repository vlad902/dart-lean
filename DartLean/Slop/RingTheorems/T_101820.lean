module

public import DartLean.Slop.RingProperties.P_144.Meta
public import DartLean.Slop.RingTheorems.T_101373
public import DartLean.Slop.RingTheorems.T_101643

@[expose] public section

/-! # Left V, right FI-injective rings are compressible

In the maximal right quotient, generalized comparability matches subidempotents
of an idempotent and its complement. The matched pair is supported on a captured
central factor. This factor is compressible by self-injectivity. Outside that
factor, the unmatched parts are separated by a central idempotent, so the
original idempotent becomes central there.
-/

namespace DartLean

open MulOpposite VRingQuotientFinite VRingCapturedSupport

namespace VRingCentralDescent

variable {B Q : Type*} [Ring B] [Ring Q]

/-- A compressible central factor gives central lifts for all corner centers
inside that factor. -/
private theorem cornerCenter_eq_of_central_factor {u : B} (hu : IsIdempotentElem u)
    (huc : u ∈ Set.center B) (hcomp : P_144 hu.Corner) (d : B) (hd : IsIdempotentElem d) :
    cornerCenter (u * d) = centerCorner (u * d) := by
  let f := PIRegularSI.cproj hu huc d
  have hf : IsIdempotentElem f := hd.map (PIRegularSI.cproj hu huc)
  have hfd : f.val = u * d := rfl
  refine Set.Subset.antisymm ?_
    (centerCorner_subset_cornerCenter (isIdempotentElem_mul_of_mem_center hu huc hd))
  intro x hx
  rw [← hfd, ← cornerCenter_corner_eq hu f, hcomp f hf] at hx
  obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hx
  exact ⟨c.val, mem_center_val_of_corner hu huc hc, rfl⟩

/-- Compress at one idempotent by separating a compressible central factor
from a factor where that idempotent is central. -/
private theorem cornerCenter_eq_of_central_cut {d u : B} (hd : IsIdempotentElem d)
    (hu : IsIdempotentElem u) (huc : u ∈ Set.center B) (hcomp : P_144 hu.Corner)
    (hcentral : (1 - u) * d ∈ Set.center B) : cornerCenter d = centerCorner d := by
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hd)
  intro x hx
  have hvc := one_sub_mem_center huc
  have hx₁ := mul_mem_cornerCenter hu huc hx
  rw [cornerCenter_eq_of_central_factor hu huc hcomp d hd] at hx₁
  have hx₂ := mul_mem_cornerCenter hu.one_sub hvc hx
  rw [cornerCenter_eq_centerCorner_of_mem_center
    (isIdempotentElem_mul_of_mem_center hu.one_sub hvc hd) hcentral] at hx₂
  obtain ⟨s, hs, hsx⟩ := hx₁
  obtain ⟨t, ht, htx⟩ := hx₂
  refine ⟨u * s + (1 - u) * t,
    Set.add_mem_center (Set.mul_mem_center huc hs) (Set.mul_mem_center hvc ht), ?_⟩
  change d * (u * s + (1 - u) * t) * d = x
  rw [mul_add, add_mul, ← mul_assoc d u, ← mul_assoc d (1 - u),
    (huc.comm d).eq.symm, (hvc.comm d).eq.symm, mul_assoc u, mul_assoc u,
    mul_assoc (1 - u), mul_assoc (1 - u),
    ← corner_mul_central hu huc d s, ← corner_mul_central hu.one_sub hvc d t] at ⊢
  change (u * d) * s * (u * d) + ((1 - u) * d) * t * ((1 - u) * d) = x
  change (u * d) * s * (u * d) = u * x at hsx
  change ((1 - u) * d) * t * ((1 - u) * d) = (1 - u) * x at htx
  rw [hsx, htx, ← add_mul, add_sub_cancel, one_mul]

/-- Once a central factor contains the two matched subidempotents, the
separation of the unmatched parts makes the complementary projection central. -/
private theorem compl_mul_mem_center_of_match {d p q t z : Q}
    (htc : t ∈ Set.center Q) (hzc : z ∈ Set.center Q)
    (htp : t * (d - p) = d - p) (htq : t * (1 - d - q) = 0)
    (hzp : z * p = p) (hzq : z * q = q) : (1 - z) * d ∈ Set.center Q := by
  have hwc := one_sub_mem_center hzc
  have hwp : (1 - z) * p = 0 := by rw [sub_mul, one_mul, hzp, sub_self]
  have hwq : (1 - z) * q = 0 := by rw [sub_mul, one_mul, hzq, sub_self]
  have hwd : (1 - z) * (d - p) = (1 - z) * d := by rw [mul_sub, hwp, sub_zero]
  have hwt : (1 - z) * (t * d) = (1 - z) * d := by
    have h₁ := congrArg (fun x => (1 - z) * x) htp
    have h₂ : (1 - z) * (t * p) = 0 := by
      rw [(htc.comm p).eq, ← mul_assoc, hwp, zero_mul]
    simpa only [mul_sub, h₂, sub_zero, hwd] using h₁
  have hwe : (1 - z) * t * (1 - d) = 0 := by
    have h₁ := congrArg (fun x => (1 - z) * x) htq
    have h₂ : (1 - z) * (t * q) = 0 := by
      rw [(htc.comm q).eq, ← mul_assoc, hwq, zero_mul]
    simpa only [mul_sub, h₂, sub_zero, mul_zero, mul_assoc] using h₁
  have heq : (1 - z) * d = (1 - z) * t := by
    rw [mul_sub, mul_one, sub_eq_zero, mul_assoc, hwt] at hwe
    exact hwe.symm
  rw [heq]
  exact Set.mul_mem_center hwc htc

end VRingCentralDescent

/-- A left V, right FI-injective ring is compressible. The captured central
factors also used for strong π-regularity supply the center lifts. -/
@[dart_ring_theorem]
theorem T_101820 {R : Type*} [Ring R] : P_75.left R ∧ P_108.right R → P_144 R := by
  rintro ⟨hV, hFI⟩
  apply (P_144.symmetric_iff R).mpr
  intro e he
  let Q := MaxLeftQuotientRing Rᵐᵒᵖ
  let j : Rᵐᵒᵖ →+* Q := MaxLeftQuotientRing.ofRing
  let d := j e
  have hd : IsIdempotentElem d := he.map j
  have hj : Function.Injective j := MaxLeftQuotientRing.ofRing_injective
  have hns := nonsingular_op hV hFI
  have hreg := MaxLeftQuotientRing.isVonNeumannRegular hns
  have hinj := MaxLeftQuotientRing.injective hns
  have hfd : (1 - d) * d = 0 := by rw [sub_mul, one_mul, hd.eq, sub_self]
  obtain ⟨t, p, q, a, b, _, htc, hp, _, hdp, hpd, hfq, hqf, hpa, haq, hqb, hbp,
      hab, hba, htp, htq⟩ := SPRRegularSI.gc_step hreg hinj hd hd.one_sub hfd
  have hbd : b * d = b := by rw [← hbp, mul_assoc, hpd]
  have hfb : (1 - d) * b = b := by rw [← hqb, ← mul_assoc, hfq]
  have haf : a * (1 - d) = a := by rw [← haq, mul_assoc, hqf]
  obtain ⟨b₀, hb₀⟩ : b ∈ Set.range j := by
    simpa only [hfb, hbd] using
      (MaxLeftQuotientRing.capture_offDiagonal hns hFI hd ⟨e, rfl⟩ b).1
  have hbase : p ∈ Set.range j := by
    apply MaxLeftQuotientRing.capture_projection hns hFI hp (a := b₀)
    rw [hb₀]
    apply le_antisymm <;> rw [Ideal.span_le, Set.singleton_subset_iff] <;>
      apply Ideal.mem_span_singleton'.mpr
    · exact ⟨b, hbp⟩
    · exact ⟨a, hab⟩
  have hap : a * p = 0 := by
    have hdap : a * ((1 - d) * p) = a * p := by rw [← mul_assoc, haf]
    rwa [sub_mul, one_mul, hdp, sub_self, mul_zero, eq_comm] at hdap
  have hpb : p * b = 0 := by
    have hpf : p * (1 - d) = 0 := by rw [mul_sub, mul_one, hpd, sub_self]
    rw [← hfb, ← mul_assoc, hpf, zero_mul]
  have hcap : ∀ x ∈ TwoSidedIdeal.span {p}, x ∈ Set.range j :=
    fun _ hx => P75.capture_span_of_mul_of_offDiagonal j hp
      (fun r => (MaxLeftQuotientRing.capture_oneSided_of_equivalent_orthogonal hns hFI hp
        hbase hab (by rw [hpa, mul_sub, mul_one, hap, sub_zero])
        (by rw [mul_assoc, hbp, sub_mul, one_mul, hpb, sub_zero]) r).1)
      (fun r => (MaxLeftQuotientRing.capture_offDiagonal hns hFI hp hbase r).1) hx
  obtain ⟨z, hz, hzc, hzp, _, hzcap⟩ := bounded_captured_factor_unop j hcap
    (exists_captured_central_factor hV hFI hp hcap)
  have hza : z * a = a := by
    calc z * a = z * (p * a) := by rw [hpa]
      _ = a := by rw [← mul_assoc, hzp, hpa]
  have hzq : z * q = q := by
    rw [← hba, ← mul_assoc, (hzc.comm b).eq, mul_assoc, hza]
  obtain ⟨u, hu, huc, huz, ⟨iso⟩⟩ := VRingCentralDescent.exists_base_corner j hj hz hzc hzcap
  have hcomp : P_144 hz.Corner := p144_of_semiprime_of_injective
    (isSemiprime_of_isVonNeumannRegular (Corner.isVonNeumannRegular hz hreg))
    (PIRegularSI.injective_corner hz hzc hinj)
  have hcentral : (1 - u) * e ∈ Set.center (Rᵐᵒᵖ) := by
    apply Semigroup.mem_center_iff.mpr
    intro x
    apply hj
    have hc := VRingCentralDescent.compl_mul_mem_center_of_match htc hzc htp htq hzp hzq
    simpa only [map_mul, map_sub, map_one, huz] using (hc.comm (j x)).symm.eq
  exact VRingCentralDescent.cornerCenter_eq_of_central_cut he hu huc
    (P_144.well_defined iso.symm hcomp) hcentral

end DartLean
