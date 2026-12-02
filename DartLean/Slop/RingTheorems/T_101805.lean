module

public import DartLean.Slop.Localization.OreStructureTheorems
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.Distributive.DistributivePiRegularHelpers
public import DartLean.Slop.PI.PISurjective
public import DartLean.Slop.RingTheorems.T_100138
public import DartLean.Slop.RingTheorems.T_100218
public import DartLean.Slop.RingTheorems.T_100432
public import DartLean.Slop.RingTheorems.T_116

/-! # Reduced PI Rickart rings are Ore

The Pierce stalks are domains because each element has a central idempotent support.
Each stalk inherits the polynomial identity and satisfies the Ore conditions by Posner's
theorem. Central idempotents then patch the local Ore equations. The patching argument is
included here. The prime PI input is Faith, *Rings and Things*, Cor. 15.7A.
The full implication uses the patching proof below.
-/

@[expose] public section

namespace DartLean

open AbelianSAMax

namespace ReducedPIRickart

universe u

variable {R : Type u} [Ring R]

local notation "Z" => Subring.center R

private theorem central (e : Z) (x : R) : x * (e : R) = (e : R) * x :=
  Subring.mem_center_iff.mp e.property x

private theorem support [IsReduced R] (h : P_72.left R) (a : R) :
    ∃ e : Z, IsIdempotentElem e ∧ ∀ x : R, x * a = 0 ↔ x * (e : R) = 0 := by
  obtain ⟨f, hf, hann⟩ := P_72_left_iff_exists_isIdempotentElem.mp h a
  let g : Z := ⟨f, Subring.mem_center_iff.mpr fun x =>
    (IsIdempotentElem.mul_comm_of_isReduced hf x).symm⟩
  have hg : IsIdempotentElem g := Subtype.ext hf.eq
  refine ⟨1 - g, hg.one_sub, fun x => ?_⟩
  rw [← mem_leftAnnihilator_singleton, hann, Ideal.mem_span_singleton']
  change (∃ z, z * f = x) ↔ x * (1 - f) = 0
  rw [mul_sub, mul_one, sub_eq_zero]
  constructor
  · rintro ⟨z, rfl⟩
    rw [mul_assoc, hf.eq]
  · intro hx
    exact ⟨x, hx.symm⟩

private theorem mk_eq_zero_iff [IsReduced R] {m : Ideal Z} (hm : m.IsMaximal) {a : R} {e : Z}
    (he : IsIdempotentElem e) (hAnn : ∀ x : R, x * a = 0 ↔ x * (e : R) = 0) :
    Ideal.Quotient.mk (pierceIdeal m) a = 0 ↔ e ∈ m := by
  constructor
  · intro ha
    obtain ⟨f, hf, hfm, haf⟩ := DistribPiReg.exists_of_mk_eq_zero hm ha
    have hfa : (f : R) * a = 0 := (central f a).symm.trans haf
    have hfe : f * e = 0 := Subtype.ext ((hAnn f).mp hfa)
    exact (hm.isPrime.mem_or_mem (hfe ▸ m.zero_mem)).resolve_left hfm
  · intro hem
    have hea : (1 - (e : R)) * a = 0 := (hAnn _).mpr (by
      rw [sub_mul, one_mul, ← Subring.coe_mul, he.eq, sub_self])
    have hae : a * (e : R) = a := by
      rw [sub_mul, one_mul, ← central e] at hea
      exact (sub_eq_zero.mp hea).symm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨e, hem, he, hae⟩

private theorem support_mul {a b : R} {e f : Z}
    (ha : ∀ x : R, x * a = 0 ↔ x * (e : R) = 0)
    (hb : ∀ x : R, x * b = 0 ↔ x * (f : R) = 0) (x : R) :
    x * (a * b) = 0 ↔ x * ((e * f : Z) : R) = 0 := by
  rw [← mul_assoc, hb, mul_assoc, central f a, ← mul_assoc, ha, mul_assoc, ← Subring.coe_mul, mul_comm f]

private theorem left [IsReduced R] (hpi : P_51 R) (hr : P_72.left R) : P_94.left R := by
  refine SerialOre.P_94_left_of_forall_exists fun a s hs => ?_
  let Q : Z → Prop := fun e => IsIdempotentElem e ∧
    ∃ c b : R, c * a = b * s ∧ ∀ x : R, x * c = 0 ↔ x * (e : R) = 0
  have hQ : Q 1 := by
    apply DistribPiReg.patch Q (fun _ h => h.1)
    · exact ⟨IsIdempotentElem.zero, 0, 0, by simp⟩
    · rintro e f ⟨he, c, b, hcb, hc⟩ ⟨hf, d, g, hdg, hd⟩
      let k : R := 1 - (e : R)
      have hce : (e : R) * c = c := by
        have h : (1 - (e : R)) * c = 0 := (hc _).mpr (by
          rw [sub_mul, one_mul, ← Subring.coe_mul, he.eq, sub_self])
        exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h)).symm
      have hek : (e : R) * k = 0 := by
        dsimp [k]
        rw [mul_sub, mul_one, ← Subring.coe_mul, he.eq, sub_self]
      have hke : k * (e : R) = 0 := (central e k).trans hek
      have hjoin : ((e + f - e * f : Z) : R) = (e : R) + k * (f : R) := by
        push_cast
        dsimp [k]
        rw [sub_mul, one_mul, add_sub_assoc]
      refine ⟨he.add_sub_mul hf, c + k * d, b + k * g, ?_, fun x => ?_⟩
      · rw [add_mul, add_mul, mul_assoc k, mul_assoc k, hcb, hdg]
      · rw [hjoin, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
        have split (p q : R) (hp : p * (e : R) = p) :
            x * p + x * k * q = 0 ↔ x * p = 0 ∧ x * k * q = 0 := by
          constructor
          · intro h
            have h' := congrArg (· * (e : R)) h
            rw [add_mul, mul_assoc x p, hp, mul_assoc (x * k), central e q, ← mul_assoc (x * k),
              mul_assoc x k, hke, mul_zero, zero_mul, add_zero, zero_mul] at h'
            exact ⟨h', by simpa [h'] using h⟩
          · rintro ⟨h1, h2⟩
            rw [h1, h2, add_zero]
        rw [split c d ((central e c).trans hce), split (e : R) (f : R)
          (congrArg Subtype.val he.eq), hc, hd]
    · intro m hm
      let I := pierceIdeal m
      let π : R →+* R ⧸ I := Ideal.Quotient.mk I
      have hzero : ∀ x y : R ⧸ I, x * y = 0 → x = 0 ∨ y = 0 := by
        intro x y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨e, he, hx⟩ := support hr x
        obtain ⟨f, hf, hy⟩ := support hr y
        rw [← map_mul, mk_eq_zero_iff hm (he.mul hf) (support_mul hx hy)]
        rw [mk_eq_zero_iff hm he hx, mk_eq_zero_iff hm hf hy]
        exact hm.isPrime.mem_or_mem
      have hp : P_9 (R ⧸ I) := fun x y h => hzero x y (by simpa using h 1)
      have hpi' := P51.P_51_of_surjective π Ideal.Quotient.mk_surjective hpi
      obtain ⟨ore⟩ := (T_100432 ⟨hpi', T_29 hp, Or.inl
        (T_116_mirror.mp (T_100138_left hp hpi')).1⟩).2.1
      have hs' : π s ≠ 0 := by
        intro h
        obtain ⟨e, _, hem, hes⟩ := DistribPiReg.exists_of_mk_eq_zero hm h
        have ez : (e : R) = 0 := (mem_nonZeroDivisors_iff.mp hs).1 _ hes
        exact hem ((Subtype.ext ez : e = 0) ▸ m.zero_mem)
      let t : nonZeroDivisors (R ⧸ I) :=
        ⟨π s, mem_nonZeroDivisors_iff.mpr
          ⟨fun x hx => (hzero _ _ hx).resolve_left hs', fun x hx => (hzero _ _ hx).resolve_right hs'⟩⟩
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (ore.oreDenom (π a) t : R ⧸ I)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ore.oreNum (π a) t)
      have hcb : π (c * a - b * s) = 0 := by
        rw [map_sub, map_mul, map_mul, sub_eq_zero]
        exact hc ▸ hb ▸ ore.ore_eq (π a) t
      obtain ⟨g, hg, hgm, hgb⟩ := DistribPiReg.exists_of_mk_eq_zero hm hcb
      obtain ⟨e, he, hce⟩ := support hr c
      have hem : e ∉ m := by
        intro h
        have hz := (mk_eq_zero_iff hm he hce).mpr h
        have h1 := (mem_nonZeroDivisors_iff.mp (ore.oreDenom (π a) t).property).1 (1 : R ⧸ I)
        rw [← hc, hz, zero_mul] at h1
        exact hs' (by rw [← mul_one (π s), h1 rfl, mul_zero])
      refine ⟨g * e, ⟨hg.mul he, (g : R) * c, (g : R) * b, ?_, ?_⟩,
        fun h => (hm.isPrime.mem_or_mem h).elim hgm hem⟩
      · have hb' : (g : R) * (c * a - b * s) = 0 := (central g _).symm.trans hgb
        simpa only [mul_sub, ← mul_assoc, sub_eq_zero] using hb'
      · intro x
        rw [← mul_assoc, hce, mul_assoc, Subring.coe_mul]
  obtain ⟨_, c, b, hcb, hc⟩ := hQ
  refine ⟨c, mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩, b, hcb⟩
  · simpa using (hc x).mp (ReducedAnn.mul_eq_zero_comm.mp hx)
  · simpa using (hc x).mp hx

end ReducedPIRickart

variable {R : Type u} [Ring R]

/-- A reduced PI ring that is left Rickart satisfies the Ore conditions on both sides. -/
@[dart_ring_theorem]
theorem T_101805 : P_10 R ∧ P_51 R ∧ P_72.left R → P_94.left R ∧ P_94.right R := by
  rintro ⟨hred, hpi, hr⟩
  let : IsReduced R := hred
  have hab : P_40 R := fun _ he => IsIdempotentElem.mul_comm_of_isReduced he
  have hr' := (P_10_and_P_72_right_of_P_72_left_of_P_40 hr hab).2
  exact ⟨ReducedPIRickart.left hpi hr,
    ReducedPIRickart.left (R := Rᵐᵒᵖ) (P_51.symmetric hpi) hr'⟩

/-- A reduced PI ring that is right Rickart satisfies the Ore conditions on both sides. -/
theorem T_101805_mirror : P_10 R ∧ P_51 R ∧ P_72.right R → P_94.left R ∧ P_94.right R :=
  fun ⟨hred, hpi, hr⟩ =>
    let h := T_101805 (R := Rᵐᵒᵖ) ⟨P_10.symmetric hred, P_51.symmetric hpi, hr⟩
    ⟨(RingProperty.left_iff_right_op R).mpr h.2, h.1⟩

end DartLean
