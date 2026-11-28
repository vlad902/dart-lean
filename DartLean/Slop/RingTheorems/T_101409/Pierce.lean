module

public import DartLean.Slop.Distributive.CoherentPIRadical
public import DartLean.Slop.Distributive.DistributivePiRegularHelpers
public import DartLean.Slop.Annihilators.CentralCover

@[expose] public section

namespace DartLean.CoherentPIRadical

/-! # Pierce patching for opposite Ore denominators

A reduced Rickart top yields domain tops on the Pierce stalks. Finite generation of the
ordinary left annihilators and regularity of a chosen denominator pass to these stalks.
-/

open AbelianSAMax

universe u

variable {R : Type u} [Ring R]

private theorem regular_mk_pierce (M : Ideal (Subring.center R)) (hM : M.IsMaximal)
    {s : R} (hs : s ∈ nonZeroDivisors R) :
    Ideal.Quotient.mk (pierceIdeal M) s ∈ nonZeroDivisors (R ⧸ pierceIdeal M) := by
  let q := Ideal.Quotient.mk (pierceIdeal M)
  obtain ⟨hsl, hsr⟩ := mem_nonZeroDivisors_iff.mp hs
  refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨e, he, hem, heq⟩ := DistribPiReg.exists_of_mk_eq_zero hM
      (show q (s * r) = 0 by rw [map_mul]; exact hx)
    have h := hsl (r * e) (by rwa [← mul_assoc])
    have he1 := DistribPiReg.mk_eq_one_of_notMem hM.isPrime he hem
    have := congrArg q h
    rwa [map_mul, he1, mul_one, map_zero] at this
  · intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨e, he, hem, heq⟩ := DistribPiReg.exists_of_mk_eq_zero hM
      (show q (r * s) = 0 by rw [map_mul]; exact hx)
    have h := hsr (r * e) (by rw [mul_assoc, ← Subring.mem_center_iff.mp e.property s, ← mul_assoc]; exact heq)
    have he1 := DistribPiReg.mk_eq_one_of_notMem hM.isPrime he hem
    have := congrArg q h
    rwa [map_mul, he1, mul_one, map_zero] at this

private theorem fg_leftAnnihilator_pierce (M : Ideal (Subring.center R)) (hM : M.IsMaximal)
    (hfg : ∀ x : R, (leftAnnihilator {x}).FG) (x : R ⧸ pierceIdeal M) :
    (leftAnnihilator {x}).FG := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  let q := Ideal.Quotient.mk (pierceIdeal M)
  have hmap : (leftAnnihilator {r}).map q = leftAnnihilator {q r} := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective, mem_leftAnnihilator_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      rw [← map_mul, mem_leftAnnihilator_singleton.mp ha, map_zero]
    · intro hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨e, he, hem, heq⟩ := DistribPiReg.exists_of_mk_eq_zero hM
        (show q (a * r) = 0 by rw [map_mul]; exact hy)
      refine ⟨a * (e : R), mem_leftAnnihilator_singleton.mpr ?_, ?_⟩
      · rw [mul_assoc, ← Subring.mem_center_iff.mp e.property r, ← mul_assoc]
        exact heq
      · rw [map_mul, DistribPiReg.mk_eq_one_of_notMem hM.isPrime he hem, mul_one]
  rw [← hmap]
  exact (hfg r).map q


open _root_.TwoSidedIdeal

theorem isNilpotent_of_power_eq_bot (P : TwoSidedIdeal R) {n : ℕ} (h : P.asIdeal ^ n = ⊥)
    {x : R} (hx : x ∈ P) : IsNilpotent x := by
  refine ⟨n, ?_⟩
  have hp : x ^ n ∈ P.asIdeal ^ n := Ideal.pow_mem_pow hx n
  rwa [h, Submodule.mem_bot] at hp

private theorem isDomain_stalk_top (P : TwoSidedIdeal R)
    (hnil : ∀ x ∈ P, IsNilpotent x) (hr : P_72.left P.ringCon.Quotient)
    (hd : P_104.right R) (M : Ideal (Subring.center R)) (hM : M.IsMaximal) :
    IsDomain ((P.asIdeal.map (Ideal.Quotient.mk (pierceIdeal M))).toTwoSided.ringCon.Quotient) := by
  let S := R ⧸ pierceIdeal M
  let q : R →+* S := Ideal.Quotient.mk (pierceIdeal M)
  let I : TwoSidedIdeal S := (P.asIdeal.map q).toTwoSided
  let Q := I.ringCon.Quotient
  let g : R →+* Q := I.ringCon.mk'.comp q
  let π := P.ringCon.mk'
  have hg : Function.Surjective g := I.ringCon.mk'_surjective.comp Ideal.Quotient.mk_surjective
  have hmk (z : R) : g z = 0 ↔ ∃ e : Subring.center R, IsIdempotentElem e ∧ e ∉ M ∧ z * (e : R) ∈ P := by
    change I.ringCon.mk' (q z) = 0 ↔ _
    rw [MarkovMaxPI.mk'_eq_zero_iff]
    rw [show q z ∈ I ↔ q z ∈ P.asIdeal.map q from Ideal.mem_toTwoSided]
    rw [Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨x, hx, heq⟩
      have hqx : q (z - x) = 0 := by rw [map_sub, heq, sub_self]
      obtain ⟨e, he, hem, hzero⟩ := DistribPiReg.exists_of_mk_eq_zero hM hqx
      refine ⟨e, he, hem, ?_⟩
      rw [sub_mul, sub_eq_zero] at hzero
      rw [hzero]
      exact P.mul_mem_right _ _ hx
    · rintro ⟨e, he, hem, hex⟩
      exact ⟨z * e, hex, by rw [map_mul, DistribPiReg.mk_eq_one_of_notMem hM.isPrime he hem, mul_one]⟩
  have h01 : (1 : Q) ≠ 0 := by
    intro h
    obtain ⟨e, he, hem, hep⟩ := (hmk 1).mp (by rwa [map_one])
    rw [one_mul] at hep
    have hE : IsIdempotentElem (e : R) := he.map (Subring.center R).subtype
    have he0 : e = 0 := Subtype.ext (hE.eq_zero_of_isNilpotent (hnil _ hep))
    exact hem (he0.symm ▸ M.zero_mem)
  let : Nontrivial Q := ⟨⟨1, 0, h01⟩⟩
  have hnd : NoZeroDivisors Q := by
    constructor
    intro a b hab
    obtain ⟨x, rfl⟩ := hg a
    obtain ⟨y, rfl⟩ := hg b
    obtain ⟨e, he, hem, hxy⟩ := (hmk (x * y)).mp (by rwa [map_mul])
    obtain ⟨D, hD⟩ := hr (π y)
    obtain ⟨f, hf, hfix⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hD
    obtain ⟨w, hw, hwf⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π
      (fun z hz => hnil z ((MarkovMaxPI.mk'_eq_zero_iff P z).mp hz))
      f (P.ringCon.mk'_surjective f) hf
    have hwc (z : R) : z * w = w * z := by
      have hwo : IsIdempotentElem (MulOpposite.op w) := congrArg MulOpposite.op hw.eq
      have h := DistributiveHelpers.idem_comm (R := Rᵐᵒᵖ) hd hwo (MulOpposite.op z)
      exact congrArg MulOpposite.unop h
    let wz : Subring.center R := ⟨w, Subring.mem_center_iff.mpr hwc⟩
    have hwz : IsIdempotentElem wz := Subtype.ext hw.eq
    by_cases hwm : wz ∈ M
    · left
      have hec : IsIdempotentElem (e * (1 - wz)) := he.mul hwz.one_sub
      have hem' : e * (1 - wz) ∉ M := by
        intro hab'
        apply hem
        have hew : e * wz ∈ M := M.mul_mem_left e hwm
        simpa [mul_sub] using M.add_mem hab' hew
      apply (hmk x).2
      refine ⟨e * (1 - wz), hec, hem', (MarkovMaxPI.mk'_eq_zero_iff P _).mp ?_⟩
      have hxe : π (x * (e : R)) * π y = 0 := by
        rw [← map_mul, mul_assoc, ← Subring.mem_center_iff.mp e.property y, ← mul_assoc]
        exact (MarkovMaxPI.mk'_eq_zero_iff P _).mpr hxy
      have h := (hfix (π (x * (e : R)))).mp (LinearMap.mem_ker.mpr hxe)
      change π (x * ((e : R) * (1 - w))) = 0
      rw [← mul_assoc, map_mul, map_sub, map_one, hwf, mul_sub, mul_one, h, sub_self]
    · right
      apply (hmk y).2
      refine ⟨wz, hwz, hwm, (MarkovMaxPI.mk'_eq_zero_iff P _).mp ?_⟩
      change π (y * w) = 0
      rw [hwc, map_mul, hwf]
      exact LinearMap.mem_ker.mp ((hfix f).mpr hf.eq)
  let : NoZeroDivisors Q := hnd
  change IsDomain Q
  exact IsDomain.mk

/-- Divide in every Pierce stalk and patch the resulting coefficients using central
idempotents. Only finite generation of principal left annihilators is used in the stalks. -/
theorem right_surjective_of_domain_stalks (P : TwoSidedIdeal R)
    [IsReduced P.ringCon.Quotient] (hd : P_104.right R) (hpi : P_51 R) (hcoh : P_87.left R)
    {n : ℕ} (hP : P.asIdeal ^ (n + 1) = ⊥)
    (hdom : ∀ {S : Type u} [Ring S] (J : TwoSidedIdeal S), IsDomain J.ringCon.Quotient →
      P_104.right S → P_51 S → (∀ x : S, (leftAnnihilator {x}).FG) →
      J.asIdeal ^ (n + 1) = ⊥ → ∀ s ∈ nonZeroDivisors S, ∀ x ∈ J, ∃ y ∈ J, y * s = x)
    (s : R) (hs : s ∈ nonZeroDivisors R) (x : R) (hx : x ∈ P) :
    ∃ y ∈ P, y * s = x := by
  classical
  let Good (e : Subring.center R) := IsIdempotentElem e ∧ ∃ y ∈ P, y * s = x * (e : R)
  have h1 : Good 1 := DistribPiReg.patch Good (fun _ h => h.1) ⟨.zero, 0, P.zero_mem, by simp⟩
    (fun e f ⟨he, u, hu, hus⟩ ⟨hf, v, hv, hvs⟩ => by
      refine ⟨he.add_sub_mul hf, u + v - v * (e : R), P.sub_mem (P.add_mem hu hv) (P.mul_mem_right _ _ hv), ?_⟩
      push_cast
      rw [sub_mul, add_mul, mul_assoc v, ← Subring.mem_center_iff.mp e.property s,
        ← mul_assoc, hus, hvs, mul_sub, mul_add]
      have hcomm : (f : R) * (e : R) = (e : R) * (f : R) :=
        Subring.mem_center_iff.mp e.property f
      rw [mul_assoc, hcomm])
    (fun M hM => by
      let S := R ⧸ pierceIdeal M
      let q : R →+* S := Ideal.Quotient.mk (pierceIdeal M)
      have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
      let J : TwoSidedIdeal S := (P.asIdeal.map q).toTwoSided
      have hmap : J.asIdeal = P.asIdeal.map q := Ideal.asIdeal_toTwoSided _
      have hpow : J.asIdeal ^ (n + 1) = ⊥ := by
        rw [hmap, ← Ideal.map_pow_of_surjective q hq, hP, Ideal.map_bot]
      have hdom' : IsDomain J.ringCon.Quotient :=
        isDomain_stalk_top P (fun _ => isNilpotent_of_power_eq_bot P hP)
          (left_rickart_quotient P hd hpi hcoh hP) hd M hM
      have hfg : ∀ r : R, (leftAnnihilator {r}).FG := fun r => by
        rw [← ker_mulRight_eq_leftAnnihilator]
        exact FPFSimpleTop.fg_ker_mulRight_of_P_87 hcoh r
      obtain ⟨y, hy, hyq⟩ := hdom J hdom' (PIRDistributive.P_104_right_of_surjective q hq hd)
        (P51.P_51_of_surjective q hq hpi) (fg_leftAnnihilator_pierce M hM hfg)
        hpow (q s) (regular_mk_pierce M hM hs) (q x) (Ideal.mem_toTwoSided.mpr (Ideal.mem_map_of_mem q hx))
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp (Ideal.mem_toTwoSided.mp hy)
      have hz : q (r * s - x) = 0 := by rw [map_sub, map_mul, hyq, sub_self]
      obtain ⟨e, he, hem, hze⟩ := DistribPiReg.exists_of_mk_eq_zero hM hz
      refine ⟨e, ⟨he, r * (e : R), P.mul_mem_right _ _ hr, ?_⟩, hem⟩
      rw [sub_mul, sub_eq_zero] at hze
      rwa [mul_assoc, ← Subring.mem_center_iff.mp e.property s, ← mul_assoc])
  obtain ⟨y, hy, hys⟩ := h1.2
  exact ⟨y, hy, by simpa using hys⟩

end DartLean.CoherentPIRadical
