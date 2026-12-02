module

public import DartLean.Slop.Distributive.DistribSITwoPrimal
public import DartLean.Slop.Annihilators.McCoyPierce
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

namespace DartLean.PIDistribSI

/-! # Two-generator extension in the Pierce stalks

A counterexample to a two-generator relation implication has a largest central
support. Complementing that support reduces the extension equation to Baer's
criterion in the original ring.
-/

open FibredChain DistribSI DistribSITwoPrimal AbelianSAMax DistribPiReg

variable {R : Type*} [Ring R]

/-- Every central subcorner on which `x` vanishes is zero. -/
def FullOn (x e : R) : Prop := ∀ d, IsCI d → d * e = d → x * d = 0 → d = 0

theorem exists_fullOn (h : Hyp0 R) {x e : R} (he : IsCI e) (hxe : x * e ≠ 0) :
    ∃ f, IsCI f ∧ f ≠ 0 ∧ f * e = f ∧ FullOn x f := by
  obtain ⟨p, hp, hxp, hpmax⟩ := exists_largest h (fun p => x * p = 0)
    (fun p q _ hxp _ => by rw [← mul_assoc, hxp, zero_mul])
    (fun S p hS _ _ _ hy => hy x (fun d hd => (hS d hd).2))
  let f := e * (1 - p)
  have hf : IsCI f := he.mul hp.one_sub
  have hfe : f * e = f := by simp only [f, he.comm (1 - p), mul_assoc, he.mul_self]
  have hfp : f * p = 0 := by
    rw [show f = e * (1 - p) from rfl, mul_assoc, hp.one_sub.comm p, hp.mul_one_sub, mul_zero]
  have hf0 : f ≠ 0 := by
    intro hz
    have hep : e * p = e := by
      change e * (1 - p) = 0 at hz
      rw [mul_sub, mul_one, sub_eq_zero] at hz
      exact hz.symm
    apply hxe
    rw [← hep, he.comm p, ← mul_assoc, hxp, zero_mul]
  refine ⟨f, hf, hf0, hfe, fun d hd hdf hxd => ?_⟩
  have hdp := hpmax d hd hxd
  calc d = d * f * p := by rw [hdf, hdp]
    _ = 0 := by rw [mul_assoc, hfp, mul_zero]

private theorem leftPair_cut {d : R} (hd : IsCI d) (a b x y : R) :
    (a * x + b * y) * d = (a * d) * x + (b * d) * y := by
  rw [add_mul, mul_assoc a x, mul_assoc b y, ← hd.comm x, ← hd.comm y, ← mul_assoc, ← mul_assoc]

theorem exists_maximal_relation_defect (h : Hyp0 R) (x y u v : R) :
    ∃ e, IsCI e ∧ (∃ a b, (a * x + b * y) * e = 0 ∧ FullOn (a * u + b * v) e) ∧
      ∀ a b, (a * x + b * y) * (1 - e) = 0 → (a * u + b * v) * (1 - e) = 0 := by
  classical
  let P (e : R) := ∃ a b, (a * x + b * y) * e = 0 ∧ FullOn (a * u + b * v) e
  have hdown (e f : R) (_he : IsCI e) (hPe : P e) (hf : IsCI f) : P (e * f) := by
    rcases hPe with ⟨a, b, hab, hf'⟩
    refine ⟨a, b, by rw [← mul_assoc, hab, zero_mul], fun d hd hde h0 => ?_⟩
    apply hf' d hd _ h0
    exact IsCI.le_trans' hde (by rw [mul_assoc, hf.comm e, ← mul_assoc, _he.mul_self])
  have hjoin (S : Set R) (e : R) (hS : ∀ d ∈ S, IsCI d ∧ P d)
      (hpw : S.Pairwise (fun d d' => d * d' = 0)) (_he : IsCI e)
      (hde : ∀ d ∈ S, d * e = d)
      (he0 : ∀ z, (∀ d ∈ S, z * d = 0) → z * e = 0) : P e := by
    let A (d : R) := if hd : d ∈ S then (hS d hd).2.choose else 0
    let B (d : R) := if hd : d ∈ S then (hS d hd).2.choose_spec.choose else 0
    have hAB {d : R} (hd : d ∈ S) :
        (A d * x + B d * y) * d = 0 ∧ FullOn (A d * u + B d * v) d := by
      simpa only [A, B, hd, ↓reduceDIte] using (hS d hd).2.choose_spec.choose_spec
    obtain ⟨a, ha⟩ := glue h S (fun d hd => (hS d hd).1) hpw A
    obtain ⟨b, hb⟩ := glue h S (fun d hd => (hS d hd).1) hpw B
    have hcut (r s : R) {d : R} (hd : d ∈ S) :
        (a * r + b * s) * d = (A d * r + B d * s) * d := by
      rw [leftPair_cut (hS d hd).1, ha d hd, hb d hd, ← leftPair_cut (hS d hd).1]
    refine ⟨a, b, he0 _ (fun d hd => (hcut x y hd).trans (hAB hd).1), fun f hf hfe h0 => ?_⟩
    have hf' : ∀ d ∈ S, f * d = 0 := by
      intro d hd
      have hdc := (hS d hd).1
      refine (hAB hd).2 (f * d) (hf.mul hdc) (by rw [mul_assoc, hdc.mul_self]) ?_
      calc
        (A d * u + B d * v) * (f * d) = ((A d * u + B d * v) * d) * f := by
          rw [mul_assoc, hf.comm d]
        _ = 0 := by rw [← hcut u v hd, mul_assoc, ← hf.comm d, ← mul_assoc, h0, zero_mul]
    exact hfe.symm.trans (he0 f hf')
  obtain ⟨e, he, hPe, hemax⟩ := exists_largest h P hdown hjoin
  refine ⟨e, he, hPe, fun a b hab => ?_⟩
  by_contra hn
  obtain ⟨f, hf, hf0, hfe, hfull⟩ := exists_fullOn h he.one_sub hn
  have hzero : (a * x + b * y) * f = 0 := by
    rw [← hfe, hf.comm (1 - e), ← mul_assoc, hab, zero_mul]
  have hff := hemax f hf ⟨a, b, hzero, hfull⟩
  rw [mul_sub, mul_one, hff, sub_self] at hfe
  exact hf0 hfe.symm

private theorem exists_mul_of_two_relations (inj : P_80.left R) {x y u v : R}
    (hrel : ∀ a b : R, a * x + b * y = 0 → a * u + b * v = 0) :
    ∃ z, x * z = u ∧ y * z = v := by
  let f : R × R →ₗ[R] R := (LinearMap.mulRight R x).coprod (LinearMap.mulRight R y)
  let g : R × R →ₗ[R] R := (LinearMap.mulRight R u).coprod (LinearMap.mulRight R v)
  have hfg : LinearMap.ker f ≤ LinearMap.ker g := by
    rintro ⟨a, b⟩ hab
    exact hrel a b hab
  let g' : LinearMap.range f →ₗ[R] R :=
    (Submodule.liftQ (LinearMap.ker f) g hfg).comp (LinearMap.quotKerEquivRange f).symm.toLinearMap
  obtain ⟨F, hF⟩ := inj.out (LinearMap.range f).subtype Subtype.val_injective g'
  have heq (ab : R × R) : F (f ab) = g ab := by
    have H := hF ⟨f ab, LinearMap.mem_range_self f ab⟩
    change F (f ab) = g' ⟨f ab, LinearMap.mem_range_self f ab⟩ at H
    rw [H]
    dsimp [g']
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    change (Submodule.liftQ (LinearMap.ker f) g hfg) (Submodule.Quotient.mk ab) = g ab
    exact Submodule.liftQ_apply _ _ _
  have hx := heq (1, 0)
  have hy := heq (0, 1)
  simp only [f, g, LinearMap.coprod_apply, LinearMap.mulRight_apply, one_mul, zero_mul, add_zero,
    zero_add] at hx hy
  have hFmul (r : R) : F r = r * F 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hFmul] at hx hy
  exact ⟨F 1, hx, hy⟩

/-- Two left-module generator assignments can be simultaneously extended in a
Pierce stalk, provided they respect every left relation there. -/
theorem pierce_exists_mul_of_two_relations (h : Hyp0 R) {M : Ideal (Subring.center R)}
    (hM : M.IsMaximal) {x y u v : R ⧸ pierceIdeal M}
    (hrel : ∀ a b, a * x + b * y = 0 → a * u + b * v = 0) :
    ∃ z, x * z = u ∧ y * z = v := by
  have : Nontrivial (R ⧸ pierceIdeal M) := McCoyPierce.nontrivial_stalk hM
  let q := Ideal.Quotient.mk (pierceIdeal M)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨e, he, ⟨a, b, hab, hfull⟩, hcomp⟩ := exists_maximal_relation_defect h x y u v
  let ez : Subring.center R := ⟨e, Subring.mem_center_iff.mpr (fun r => (he.comm r).symm)⟩
  have hqE : q e = 0 := by
    by_cases hem : ez ∈ M
    · exact mk_eq_zero_of_mem (show IsIdempotentElem ez from Subtype.ext he.mul_self) hem
    · have hqE1 : q e = 1 := mk_eq_one_of_notMem hM.isPrime (Subtype.ext he.mul_self) hem
      have hqL : q (a * x + b * y) = 0 := by
        have := congrArg q hab
        simpa only [map_mul, hqE1, mul_one, map_zero] using this
      have hqR : q (a * u + b * v) = 0 := by
        simp only [map_add, map_mul] at hqL ⊢
        exact hrel _ _ hqL
      obtain ⟨d, hd, hdm, hd0⟩ := exists_of_mk_eq_zero hM hqR
      have hdc : IsCI (d : R) := ⟨hd.map (Subring.center R).subtype,
        fun r => (Subring.mem_center_iff.mp d.property r).symm⟩
      have hde : (d : R) * e = 0 := hfull _ (hdc.mul he) (by rw [mul_assoc, he.mul_self])
        (by rw [← mul_assoc, hd0, zero_mul])
      have hqD := mk_eq_one_of_notMem hM.isPrime hd hdm
      have := congrArg q hde
      rw [map_mul, hqD, hqE1, one_mul, map_zero] at this
      exact (one_ne_zero this).elim
  have hqF : q (1 - e) = 1 := by rw [map_sub, map_one, hqE, sub_zero]
  obtain ⟨z, hz1, hz2⟩ := exists_mul_of_two_relations h.inj
    (x := x * (1 - e)) (y := y * (1 - e)) (u := u * (1 - e)) (v := v * (1 - e))
    (fun a b hab => by simpa only [add_mul, mul_assoc] using
      hcomp a b (by simpa only [add_mul, mul_assoc] using hab))
  refine ⟨q z, ?_, ?_⟩
  · have := congrArg q hz1
    simpa only [map_mul, hqF, mul_one] using this
  · have := congrArg q hz2
    simpa only [map_mul, hqF, mul_one] using this

end DartLean.PIDistribSI
