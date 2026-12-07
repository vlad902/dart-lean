module

public import DartLean.RingTheorems.T_107
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.FPF.FPFSemiregularBiregular
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.RingProperties.P_46.Meta
public import DartLean.Slop.RingTheorems.T_101520
public import DartLean.Slop.RingTheorems.T_101065
public import DartLean.Slop.RingTheorems.T_123
public import DartLean.Slop.RingTheorems.T_135
public import DartLean.Slop.RingTheorems.T_126

import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

/-! # Central support of a π-regular shift defect

A full defect can be spread across a finite number of shifts to produce two dual pairs.
The resulting corner is regular, and the same shifts make its off-diagonal components
regular. If the corner is central modulo the radical, those components vanish.
-/

namespace DartLean.PiRegularShiftDefect

open FPFBireg MulOpposite

universe u

variable {R : Type u} [Ring R]

local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

private theorem exists_dual_pairs_of_full_defect {s t : R} (hts : t * s = 1)
    (hfull : 1 ∈ Igen (1 - s * t)) :
    ∃ k : ℕ, ∃ a b : R, a * b = 1 ∧ a * s ^ k = 0 ∧ t ^ k * b = 0 := by
  let d := 1 - s * t
  have hd : IsIdempotentElem d := (show IsIdempotentElem (s * t) from
    by rw [IsIdempotentElem, mul_assoc, ← mul_assoc t, hts, one_mul]).one_sub
  have hds : d * s = 0 := by dsimp [d]; rw [sub_mul, one_mul, mul_assoc, hts, mul_one, sub_self]
  have htd : t * d = 0 := by dsimp [d]; rw [mul_sub, mul_one, ← mul_assoc, hts, one_mul, sub_self]
  have h (z : R) (hz : z ∈ Igen d) :
      ∃ k : ℕ, ∃ a b : R, a * b = z ∧ a * s ^ k = 0 ∧ t ^ k * b = 0 := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact ⟨1, d, d * r, by rw [← mul_assoc, hd.eq], by simpa using hds,
        by rw [pow_one, ← mul_assoc, htd, zero_mul]⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, a, b, hab, ha, hb⟩ := hx
      obtain ⟨l, c, e, hce, hc, he⟩ := hy
      have hts' : t ^ k * s ^ k = 1 := pow_mul_pow_eq_one _ hts
      refine ⟨k + l, a + c * t ^ k, b + s ^ k * e, ?_, ?_, ?_⟩
      · calc
          _ = a * b + (a * s ^ k) * e + c * (t ^ k * b) + c * (t ^ k * s ^ k) * e := by
            noncomm_ring
          _ = x + y := by rw [hab, ha, hb, hts']; simp [hce]
      · rw [pow_add]
        calc
          _ = (a * s ^ k) * s ^ l + c * (t ^ k * s ^ k) * s ^ l := by noncomm_ring
          _ = 0 := by simp [ha, hc, hts']
      · rw [Nat.add_comm k l, pow_add]
        calc
          _ = t ^ l * (t ^ k * b) + t ^ l * (t ^ k * s ^ k) * e := by noncomm_ring
          _ = 0 := by simp [hb, he, hts']
    | smul r x _ hx =>
      obtain ⟨k, a, b, hab, ha, hb⟩ := hx
      exact ⟨k, r * a, b, by rw [mul_assoc, hab, smul_eq_mul], by rw [mul_assoc, ha, mul_zero], hb⟩
  exact h 1 hfull

/-- An off-diagonal element killed by a left inverse of a shift is regular. -/
private theorem regular_offdiag (hπ : P_46 R) {p s t m : R}
    (hts : t * s = p) (hsp : s * p = s) (hps : p * s = s) (hpm : p * m = m)
    (hmp : m * p = 0) (htm : t * m = 0) :
    ∃ y : R, m * y * m = m := by
  let x := s + m
  have hms : m * s = 0 := by rw [← hps, ← mul_assoc, hmp, zero_mul]
  have hmm : m * m = 0 := by nth_rw 2 [← hpm]; rw [← mul_assoc, hmp, zero_mul]
  have hxpow (k : ℕ) : x ^ (k + 1) = s ^ (k + 1) + s ^ k * m := by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [pow_succ x, ih, show x = s + m from rfl, mul_add, add_mul, add_mul,
        ← pow_succ, mul_assoc _ m s, mul_assoc _ m m, hms, hmm]
      simp
  have hts_pow (k : ℕ) : t ^ (k + 1) * s ^ (k + 1) = p := by
    have hc : Commute p s := hps.trans hsp.symm
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ t, pow_succ' s]
      have hpp : p * p = p := by
        calc
          p * p = t * (s * p) := by rw [← hts, mul_assoc, hts]
          _ = p := by rw [hsp, hts]
      calc
        _ = t ^ (k + 1) * (t * s) * s ^ (k + 1) := by noncomm_ring
        _ = p := by
          rw [hts, mul_assoc, hc.pow_right (k + 1), ← mul_assoc, ih, hpp]
  have hcancel (k : ℕ) : t ^ k * (s ^ k * m) = m := by
    cases k with
    | zero => simp
    | succ k => rw [← mul_assoc, hts_pow, hpm]
  obtain ⟨y, n, hn, hy⟩ := hπ x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hright : x ^ (k + 1) * (1 - p) = s ^ k * m := by
    rw [hxpow, add_mul, pow_succ s, mul_assoc, mul_sub s, mul_one, hsp, sub_self, mul_zero,
      zero_add, mul_assoc, mul_sub m, mul_one, hmp, sub_zero]
  let d := p - s * t
  have hdS : d * s = 0 := by dsimp [d]; rw [sub_mul, hps, mul_assoc, hts, hsp, sub_self]
  have hdm : d * m = m := by dsimp [d]; rw [sub_mul, hpm, mul_assoc, htm, mul_zero, sub_zero]
  have hleft : d * t ^ k * x ^ (k + 1) = m := by
    have hz : d * (t ^ k * s ^ k) * s = 0 := by
      cases k with
      | zero => simpa using hdS
      | succ k => rw [hts_pow, mul_assoc, hps, hdS]
    rw [hxpow, pow_succ s]
    calc
      _ = d * (t ^ k * s ^ k) * s + d * (t ^ k * (s ^ k * m)) := by noncomm_ring
      _ = m := by rw [hz, hcancel, hdm, zero_add]
  refine ⟨y * s ^ k, ?_⟩
  calc
    m * (y * s ^ k) * m = (d * t ^ k * x ^ (k + 1)) * y * (x ^ (k + 1) * (1 - p)) := by
      rw [hleft, hright]; simp only [mul_assoc]
    _ = d * t ^ k * (x ^ (k + 1) * y * x ^ (k + 1)) * (1 - p) := by
      simp only [mul_assoc]
    _ = m := by
      rw [hy]
      change (d * t ^ k * x ^ (k + 1)) * (1 - p) = m
      rw [hleft, mul_sub, mul_one, hmp, sub_zero]

private theorem offdiag_eq_zero (hπ : P_46 R) {p s t a b : R} (hp : IsIdempotentElem p)
    (hts : t * s = p) (hsp : s * p = s) (hps : p * s = s)
    (hab : a * b = p) (htb : t * b = 0) (hbp : b * p = b) (hpb : p * b = b)
    {r : R} (hr : p * r * (1 - p) ∈ Ring.jacobson R) :
    p * r * (1 - p) = 0 := by
  let m := b * r * (1 - p)
  have hmJ : m ∈ Ring.jacobson R := by
    have h := Ideal.mul_mem_left (Ring.jacobson R) b hr
    simpa only [m, ← mul_assoc, hbp] using h
  have hpm : p * m = m := by dsimp [m]; rw [← mul_assoc p, ← mul_assoc p, hpb]
  have hmp : m * p = 0 := by
    dsimp [m]
    rw [mul_assoc, sub_mul, one_mul, hp.eq, sub_self, mul_zero]
  have htm : t * m = 0 := by
    dsimp [m]
    rw [← mul_assoc t, ← mul_assoc t, htb, zero_mul, zero_mul]
  obtain ⟨y, hy⟩ := regular_offdiag hπ hts hsp hps hpm hmp htm
  have hunit : IsUnit (1 - y * m) := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
    (Ideal.mul_mem_left (Ring.jacobson R) y hmJ)
  have hm0 : m = 0 := hunit.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, ← mul_assoc, hy, sub_self])
  have hm' := congrArg (a * ·) hm0
  rwa [show a * m = (a * b) * r * (1 - p) by dsimp [m]; simp only [mul_assoc],
    hab, mul_zero] at hm'

private theorem central_compress_mul {p : R} (hp : IsIdempotentElem p)
    (hc : ∀ r : R, Commute p r) (x y : R) :
    (p * x * p) * (p * y * p) = p * (x * y) * p := by
  have h (z : R) : p * z * p = z * p := by rw [(hc z).eq, mul_assoc, hp.eq]
  rw [h x, h y, h (x * y), mul_assoc x, ← mul_assoc p, (hc y).eq, mul_assoc y, hp.eq,
    ← mul_assoc]

/-- A nonzero defect with central support in the radical quotient contradicts left FPF. -/
theorem false_of_central_defect_support (hπ : P_46 R) (hfpf : P_79.left R)
    {s t : R} (hts : t * s = 1) (hst : s * t ≠ 1)
    {c : R ⧸ Ring.jacobson R}
    (hc : IsIdempotentElem c) (hcentral : ∀ b, Commute c b)
    (hcMem : c ∈ Igen (π (1 - s * t))) (hfix : π (1 - s * t) * c = π (1 - s * t)) :
    False := by
  have hex : IsExchange R := T_126 hπ
  obtain ⟨p, hp, hpmap⟩ := hex.exists_isIdempotentElem_map_eq π Ideal.Quotient.mk_surjective hc
  let S := hp.compress s
  let T₀ := hp.compress t
  let Q := Corner.quotHom hp
  have hmap (z : R) : (Q (hp.compress z)).val = c * π z * c := by
    rw [show (Q (hp.compress z)).val = π (hp.compress z).val from rfl,
      IsIdempotentElem.val_compress, map_mul, map_mul, hpmap]
  have hmap_one : (Q 1).val = c := by rw [map_one]; exact hpmap
  have htS : Q (T₀ * S) = 1 := by
    apply Subtype.ext
    change (Q (T₀ * S)).val = (Q 1).val
    rw [map_mul]
    change (Q T₀).val * (Q S).val = (Q 1).val
    rw [hmap, hmap, hmap_one]
    calc
      _ = c * (π t * π s) * c := by
        exact central_compress_mul hc hcentral _ _
      _ = c := by rw [← map_mul, hts, map_one, mul_one, hc.eq]
  have hunit : IsUnit (T₀ * S) := by
    have hmem : 1 - T₀ * S ∈ Ring.jacobson hp.Corner := by
      rw [← Corner.ker_quotHom hp, RingHom.mem_ker, map_sub, map_one, htS, sub_self]
    simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hmem
  obtain ⟨u, hu⟩ := hunit
  let T : hp.Corner := ↑u⁻¹ * T₀
  have hTS : T * S = 1 := by rw [show T = ↑u⁻¹ * T₀ from rfl, mul_assoc, ← hu, Units.inv_mul]
  have hQT : Q T = Q T₀ := by
    have hQu : Q (u : hp.Corner) = 1 := hu ▸ htS
    have hQinv : Q (↑u⁻¹ : hp.Corner) = 1 := by
      have hh := congrArg Q (Units.inv_mul u)
      rwa [map_mul, hQu, mul_one, map_one] at hh
    rw [show T = ↑u⁻¹ * T₀ from rfl, map_mul, hQinv, one_mul]
  let f : hp.Corner := 1 - S * T
  have hfm : π f.val = π (1 - s * t) := by
    change (Q f).val = _
    have hcalc : Q f = 1 - Q S * Q T₀ := by rw [show f = 1 - S * T from rfl,
      map_sub, map_one, map_mul, hQT]
    rw [hcalc]
    change (Q 1).val - (Q S).val * (Q T₀).val = _
    rw [hmap_one, hmap, hmap, central_compress_mul hc hcentral]
    calc
      _ = c * π (1 - s * t) * c := by rw [map_sub, map_one, map_mul, mul_sub, mul_one, sub_mul, hc.eq]
      _ = _ := by rw [(hcentral (π (1 - s * t))).eq, mul_assoc, hc.eq, hfix]
  rw [← hfm] at hcMem
  obtain ⟨w, hw, hwmap⟩ := exists_preimage_Igen f.val hcMem
  have hmem (z : R) (hz : z ∈ Igen f.val) : ∀ a : R, hp.compress (a * z) ∈ Igen f := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      intro a
      have h : hp.compress (a * (f.val * r)) = hp.compress a * f * hp.compress r := Subtype.ext (by
        simp only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_mul]
        have hleft : (p * a * p) * f.val = p * a * f.val := by
          rw [mul_assoc, hp.mul_corner_val]
        have hright : f.val * (p * r * p) = f.val * r * p := by
          rw [← mul_assoc f.val, ← mul_assoc f.val, hp.corner_val_mul]
        rw [mul_assoc (p * a * p), hright, ← mul_assoc (p * a * p), ← mul_assoc (p * a * p), hleft]
        noncomm_ring)
      rw [h, mul_assoc]
      exact (Igen f).smul_mem (hp.compress a) (mul_mem_Igen_left f (hp.compress r))
    | zero => intro a; simp
    | add x y _ _ hx hy =>
      intro a
      rw [mul_add, hp.compress_add]
      exact (Igen f).add_mem (hx a) (hy a)
    | smul a x _ hx =>
      intro b
      simpa only [smul_eq_mul, mul_assoc] using hx (b * a)
  have hW : IsUnit (hp.compress w) := by
    have hz : Q (hp.compress w) = 1 := by
      apply Subtype.ext
      change (Q (hp.compress w)).val = (Q 1).val
      rw [hmap, hwmap, hc.eq, hc.eq, hmap_one]
    have hrad : 1 - hp.compress w ∈ Ring.jacobson hp.Corner := by
      rw [← Corner.ker_quotHom hp, RingHom.mem_ker, map_sub, map_one, hz, sub_self]
    simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hrad
  obtain ⟨i, hi⟩ := hW.exists_left_inv
  have hfull : 1 ∈ Igen f := hi ▸ (Igen f).smul_mem i (by simpa only [one_mul] using hmem w hw 1)
  obtain ⟨k, a, b, hab, ha, hb⟩ := exists_dual_pairs_of_full_defect hTS hfull
  have hpow : T ^ k * S ^ k = 1 := pow_mul_pow_eq_one _ hTS
  have hreg := isVonNeumannRegular_of_dual_pairs (MP_7_P_46 hp hπ) hpow ha hab
  have hinJ (r : R) : p * r * (1 - p) ∈ Ring.jacobson R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_mul, map_sub, map_one, hpmap, (hcentral (π r)).eq,
      mul_assoc, mul_sub, mul_one, hc.eq, sub_self, mul_zero]
  have hpow' : (T ^ k).val * (S ^ k).val = p := congrArg Subtype.val hpow
  have hab' : a.val * b.val = p := congrArg Subtype.val hab
  have ha' : a.val * (S ^ k).val = 0 := congrArg Subtype.val ha
  have hb' : (T ^ k).val * b.val = 0 := congrArg Subtype.val hb
  have hleft (r : R) : p * r * (1 - p) = 0 :=
    offdiag_eq_zero hπ hp hpow' (hp.corner_val_mul _) (hp.mul_corner_val _) hab' hb'
      (hp.corner_val_mul b) (hp.mul_corner_val b) (hinJ r)
  have hright (r : R) : (1 - p) * r * p = 0 := by
    have hj : (1 - p) * r * p ∈ Ring.jacobson R := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, map_mul, map_sub, map_one, hpmap, mul_assoc, ← (hcentral (π r)).eq,
        ← mul_assoc, sub_mul, one_mul, hc.eq, sub_self, zero_mul]
    have hop : op p * op r * (1 - op p) = 0 :=
      offdiag_eq_zero (s := op (T ^ k).val) (t := op (S ^ k).val)
        (a := op b.val) (b := op a.val) (P_46.symmetric hπ) (show IsIdempotentElem (op p) from congrArg op hp.eq)
        (show op (S ^ k).val * op (T ^ k).val = op p from congrArg op hpow')
        (congrArg op (hp.mul_corner_val (T ^ k))) (congrArg op (hp.corner_val_mul (T ^ k)))
        (congrArg op hab') (congrArg op ha')
        (congrArg op (hp.mul_corner_val a)) (congrArg op (hp.corner_val_mul a))
        (by simpa [op_mul, mul_assoc] using TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
    simpa [mul_assoc] using congrArg unop hop
  have hcp (r : R) : Commute p r := by
    change p * r = r * p
    have hl := hleft r
    have hr := hright r
    rw [mul_sub, mul_one, sub_eq_zero] at hl
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hr
    exact hl.trans hr.symm
  have hfpfC : P_79.left hp.Corner := FPFNoetherianSemiprime.P_79_left_corner hp
    (Semigroup.mem_center_iff.mpr fun r => (hcp r).eq.symm) hfpf
  let hdf : IsDedekindFiniteMonoid hp.Corner := T_107 (T_135 (T_123 (T_101065 ⟨hreg, hfpfC⟩)))
  have hST := @IsDedekindFiniteMonoid.mul_eq_one_symm _ _ hdf _ _ hTS
  have hzero : π f.val = 0 := by
    have hf0 : f = 0 := sub_eq_zero.mpr hST.symm
    rw [hf0]; exact map_zero π
  have hdJ : 1 - s * t ∈ Ring.jacobson R :=
    Ideal.Quotient.eq_zero_iff_mem.mp (hfm ▸ hzero)
  have hId : IsIdempotentElem (s * t) := by
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc t, hts, one_mul]
  exact hst (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_mem_jacobson hId.one_sub hdJ)).symm

end DartLean.PiRegularShiftDefect
