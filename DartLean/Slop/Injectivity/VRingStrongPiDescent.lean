module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Injectivity.VRingCapturedIdeal
public import DartLean.Slop.Localization.FIMaximalQuotient
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.RingProperties.P_45.Def

@[expose] public section

/-! # Strong π-regularity from captured central factors

For an element with image idempotent `d`, a captured central factor contains the contribution
from its off-diagonal component. On the complementary factor the element is a unit in the
corner at its image idempotent. Principal injectivity returns the inverse to the base ring.
-/

namespace DartLean.VRingStrongPiDescent

variable {B Q : Type*} [Ring B] [Ring Q] [IsDedekindFiniteMonoid Q]

private theorem reverse_product {e x y : Q} (he : IsIdempotentElem e)
    (hx : e * x = x ∧ x * e = x) (hy : e * y = y ∧ y * e = y)
    (hxy : x * y = e) : y * x = e := by
  let : IsDedekindFiniteMonoid he.Corner := Corner.isDedekindFiniteMonoid he
  let X : he.Corner := ⟨x, (Subsemigroup.mem_corner_iff he).2 hx⟩
  let Y : he.Corner := ⟨y, (Subsemigroup.mem_corner_iff he).2 hy⟩
  have hh : X * Y = 1 := Subtype.ext hxy
  have hrev : Y * X = 1 := mul_eq_one_symm hh
  exact congrArg Subtype.val hrev

/-- Suppose that for each element of a left FI-injective ring an image projection in a directly
finite overring is defined over the base ring. If each remaining off-diagonal term is supported
on a captured strongly π-regular central factor, the base ring is strongly π-regular. -/
theorem P_45_of_central_cuts (j : B →+* Q) (hj : Function.Injective j) (hFI : P_108.left B)
    (hproj : ∀ a : B, ∃ d : B, IsIdempotentElem d ∧ Ideal.span {j a} = Ideal.span {j d})
    (hcut : ∀ a d : B, IsIdempotentElem d → Ideal.span {j a} = Ideal.span {j d} →
      ∃ z : Q, ∃ hz : IsIdempotentElem z, z ∈ Set.center Q ∧
        (1 - z) * ((1 - j d) * j a) = 0 ∧ P_45 hz.Corner ∧
        ∀ q : Q, z * q ∈ Set.range j) : P_45 B := by
  apply (P_45.symmetric_iff B).mpr
  intro a
  change ∃ (n : ℕ) (y : Bᵐᵒᵖ), 0 < n ∧ a ^ n = a ^ (n + 1) * y
  let b := a.unop
  obtain ⟨d, hd, hgen⟩ := hproj b
  obtain ⟨z, hz, hzcen, hzoff, hzspr, hzcap⟩ := hcut b d hd hgen
  obtain ⟨z₀, hz₀⟩ := hzcap 1
  rw [mul_one] at hz₀
  let a₀ := (1 - z₀) * b
  let d₀ := (1 - z₀) * d
  let A := j a₀
  let D := j d₀
  let w := 1 - z
  have hw (q : Q) : q * w = w * q := by
    change q * (1 - z) = (1 - z) * q
    rw [mul_sub, sub_mul, mul_one, one_mul, hzcen.comm q]
  have hwid : w * w = w := by
    change (1 - z) * (1 - z) = 1 - z
    rw [sub_mul, one_mul, mul_sub, mul_one, hz.eq, sub_self, sub_zero]
  have hA : A = w * j b := by simp only [A, a₀, map_mul, map_sub, map_one, hz₀, w]
  have hD : D = w * j d := by simp only [D, d₀, map_mul, map_sub, map_one, hz₀, w]
  have hDi : IsIdempotentElem D := by
    change D * D = D
    rw [hD, ← mul_assoc, mul_assoc w (j d) w, hw (j d),
      ← mul_assoc w w (j d), hwid, mul_assoc, (hd.map j).eq]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (hgen ▸ Ideal.mem_span_singleton_self (j b))
  have hbd : j b * j d = j b := by rw [← hr, mul_assoc, (hd.map j).eq]
  have hDA : D * j b = A := by
    have h : w * ((1 - j d) * j b) = 0 := hzoff
    have hinner : (1 - j d) * j b = j b - j d * j b := by rw [sub_mul, one_mul]
    rw [hinner, mul_sub, sub_eq_zero] at h
    simpa only [hD, hA, mul_assoc] using h.symm
  have hAD : j b * D = A := by
    rw [hD, ← mul_assoc, hw (j b), mul_assoc, hbd, ← hA]
  have hDw : D * w = D := by rw [hD, mul_assoc, hw (j d), ← mul_assoc, hwid]
  have hDA' : D * A = A := by rw [hA, ← mul_assoc, hDw, hDA, ← hA]
  have hAD' : A * D = A := by rw [hA, mul_assoc, hAD, ← hA, hA, ← mul_assoc, hwid]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp
    (hgen.symm ▸ Ideal.mem_span_singleton_self (j d))
  let C := (D * s) * D
  have hsA : s * A = w * j d := by rw [hA, ← mul_assoc, hw s, mul_assoc, hs]
  have hCA : C * A = D := by
    calc
      C * A = D * (s * A) := by
        change ((D * s) * D) * A = _
        rw [mul_assoc (D * s), hDA', mul_assoc]
      _ = D * (w * j d) := by rw [hsA]
      _ = D := by rw [← hD, hDi.eq]
  have hDC : D * C = C := by
    change D * ((D * s) * D) = (D * s) * D
    rw [← mul_assoc, ← mul_assoc, hDi.eq]
  have hCD : C * D = C := by
    change ((D * s) * D) * D = (D * s) * D
    rw [mul_assoc, hDi.eq]
  have hAC := reverse_product hDi ⟨hDC, hCD⟩ ⟨hDA', hAD'⟩ hCA
  obtain ⟨t, ht⟩ := (P_95_iff B).mp (T_160 hFI) a₀ d₀ (by
    intro x hx
    apply hj
    have hh := congrArg j hx
    rw [map_mul, map_zero] at hh
    rw [map_mul, map_zero]
    change j x * D = 0
    rw [← hAC, ← mul_assoc, hh, zero_mul])
  let T := (D * j t) * D
  have hT : A * T = D := by
    have hAt : A * j t = D := by
      change j a₀ * j t = j d₀
      rw [← map_mul, ht]
    change A * ((D * j t) * D) = D
    rw [← mul_assoc, ← mul_assoc, hAD', hAt, hDi.eq]
  have hDT : D * T = T := by
    change D * ((D * j t) * D) = (D * j t) * D
    rw [← mul_assoc, ← mul_assoc, hDi.eq]
  have hTD : T * D = T := by
    change ((D * j t) * D) * D = (D * j t) * D
    rw [mul_assoc, hDi.eq]
  have hTA := reverse_product hDi ⟨hDA', hAD'⟩ ⟨hDT, hTD⟩ hT
  let f := PIRegularSI.cproj hz hzcen
  obtain ⟨n, y, hn, hy⟩ := (P_45.symmetric_iff hz.Corner).mp hzspr (MulOpposite.op (f (j b)))
  have hy' : (f (j b)) ^ n = y.unop * (f (j b)) ^ (n + 1) := by
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_pow] using
      congrArg MulOpposite.unop hy
  rw [← map_pow f, ← map_pow f] at hy'
  have hzpow : z * j b ^ n = y.unop.val * (z * j b ^ (n + 1)) :=
    congrArg Subtype.val hy'
  obtain ⟨v, hv⟩ := hzcap y.unop.val
  rw [Corner.mul_val hz] at hv
  have hrest : w * j b ^ n = (T * w) * j b ^ (n + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hcoef : D = T * w * j b := by rw [mul_assoc, ← hA, hTA]
    calc
      w * j b ^ (m + 1) = A * j b ^ m := by rw [pow_succ', ← mul_assoc, hA]
      _ = D * j b ^ (m + 1) := by rw [pow_succ', ← mul_assoc, hDA]
      _ = _ := by rw [hcoef, mul_assoc, ← pow_succ']
  have hsum : j b ^ n = (y.unop.val * z + T * w) * j b ^ (n + 1) := by
    calc
      j b ^ n = z * j b ^ n + w * j b ^ n := by
        change _ = _ + (1 - z) * j b ^ n
        rw [sub_mul, one_mul, add_sub_cancel]
      _ = _ := by simp only [hzpow, hrest, add_mul, mul_assoc]
  refine ⟨n, MulOpposite.op (v * z₀ + (d₀ * t * d₀) * (1 - z₀)), hn, ?_⟩
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_op]
  apply hj
  simp only [map_pow, map_add, map_sub, map_mul, map_one, hz₀, hv]
  exact hsum


section MaximalQuotient

open MaxLeftQuotientRing

local notation "Qmax" => MaxLeftQuotientRing B
local notation "j" => (ofRing : B →+* Qmax)

/-- The off-diagonal term of an element has a principal left ideal generated by an
idempotent whose two-sided ideal is captured. Its equivalence to an orthogonal summand
comes from splitting the off-diagonal map. -/
theorem exists_captured_offDiagonal_projection (hns : IsLeftNonsingular B)
    (hFI : P_108.left B) (a d : B) (hd : IsIdempotentElem d) (had : j a * j d = j a) :
    ∃ p : Qmax, IsIdempotentElem p ∧ Ideal.span {(1 - j d) * j a} = Ideal.span {p} ∧
      ∀ q ∈ TwoSidedIdeal.span {p}, q ∈ Set.range j := by
  set x := (1 - j d) * j a with hx
  have hxd : x * j d = x := by rw [hx, mul_assoc, had]
  obtain ⟨e, he, hxe, hemem, hgen⟩ :=
    exists_isIdempotentElem_span_singleton_eq (isVonNeumannRegular hns) x
  have hed : e * j d = e := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hemem
    rw [← hr, mul_assoc, hxd]
  set p := j d * e with hpdef
  have hep : e * p = e := by rw [hpdef, ← mul_assoc, hed, he.eq]
  have hp : IsIdempotentElem p := by
    change (j d * e) * p = j d * e
    rw [mul_assoc, hep]
  have hpd : p * j d = p := by simp only [p, mul_assoc, hed]
  have hdp : j d * p = p := by simp only [p, ← mul_assoc, (hd.map j).eq]
  have hxp : x * p = x := by rw [hpdef, ← mul_assoc, hxd, hxe]
  have hpx : p * x = 0 := by
    rw [hx, ← mul_assoc, mul_sub, mul_one, hpd, sub_self, zero_mul]
  have hg : Ideal.span {x} = Ideal.span {p} := by
    refine hgen.trans (le_antisymm ?_ ?_)
    all_goals rw [Ideal.span_le, Set.singleton_subset_iff]
    · exact Ideal.mem_span_singleton'.mpr ⟨e, hep⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨j d, rfl⟩
  have hxmap : j ((1 - d) * a) = x := by simp only [map_mul, map_one, map_sub, x]
  have hmapgen : Ideal.span {j ((1 - d) * a)} = Ideal.span {p} := hxmap.symm ▸ hg
  have hbase := capture_projection hns hFI hp hmapgen
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp
    (hg.symm ▸ Ideal.mem_span_singleton_self p)
  set u := p * s * (1 - j d) with hudef
  have hux : u * x = p := by
    have hfix : (1 - j d) * x = x := by
      change (1 - j d) * ((1 - j d) * j a) = _
      rw [← mul_assoc, sub_mul, one_mul, mul_sub, mul_one, (hd.map j).eq, sub_self, sub_zero]
    rw [hudef, mul_assoc, hfix, mul_assoc, hs, hp.eq]
  have hu : p * u * (1 - p) = u := by
    have hup : u * p = 0 := by
      rw [hudef, mul_assoc, sub_mul, one_mul, hdp, sub_self, mul_zero]
    rw [mul_sub, mul_one, mul_assoc p u p, hup, mul_zero, sub_zero]
    change p * (p * s * (1 - j d)) = _
    rw [← mul_assoc, ← mul_assoc, hp.eq]
  have hv : (1 - p) * x * p = x := by rw [sub_mul, one_mul, hpx, sub_zero, hxp]
  refine ⟨p, hp, hg, ?_⟩
  intro q hq
  exact P75.capture_span_of_mul_of_offDiagonal j hp
    (fun y => (capture_oneSided_of_equivalent_orthogonal hns hFI hp hbase hux hu hv y).1)
    (fun y => (capture_offDiagonal hns hFI hp hbase y).1) hq

/-- It suffices to bound the central support of every nonzero idempotent whose two-sided
ideal in the maximal quotient ring is captured by the base ring. -/
theorem P_45_of_bounded_captured_factors [IsDedekindFiniteMonoid Qmax]
    (hns : IsLeftNonsingular B) (hFI : P_108.left B)
    (hbounded : ∀ p : Qmax, IsIdempotentElem p → p ≠ 0 →
      (∀ q ∈ TwoSidedIdeal.span {p}, q ∈ Set.range j) →
      ∃ z : Qmax, ∃ hz : IsIdempotentElem z, z ∈ Set.center Qmax ∧ z * p = p ∧
        P_45 hz.Corner ∧ ∀ q : Qmax, z * q ∈ Set.range j) : P_45 B := by
  refine P_45_of_central_cuts j ofRing_injective hFI ?_ ?_
  · intro a
    obtain ⟨p, hp, _, _, hgen⟩ :=
      exists_isIdempotentElem_span_singleton_eq (isVonNeumannRegular hns) (j a)
    obtain ⟨d, hd⟩ := capture_projection hns hFI hp hgen
    exact ⟨d, ofRing_injective (by rw [map_mul, hd, hp.eq]), hd ▸ hgen⟩
  · intro a d hd hgen
    have had : j a * j d = j a := by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
        (hgen ▸ Ideal.mem_span_singleton_self (j a))
      rw [← hr, mul_assoc, (hd.map j).eq]
    obtain ⟨p, hp, hg, hcap⟩ := exists_captured_offDiagonal_projection hns hFI a d hd had
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (hg ▸ Ideal.mem_span_singleton_self ((1 - j d) * j a))
    by_cases hp₀ : p = 0
    · have hzero : IsIdempotentElem (0 : Qmax) := by simp [IsIdempotentElem]
      refine ⟨0, hzero, Set.zero_mem_center, ?_, ?_, fun _ => ⟨0, by simp⟩⟩
      · rw [← hr, hp₀, mul_zero, mul_zero]
      · intro x
        refine ⟨1, 0, Nat.one_pos, ?_⟩
        apply Subtype.ext
        exact (Corner.mul_val hzero _).symm.trans (by simp)
    obtain ⟨z, hz, hzcen, hzp, hzspr, hzcap⟩ := hbounded p hp hp₀ hcap
    refine ⟨z, hz, hzcen, ?_, hzspr, hzcap⟩
    rw [← hr, sub_mul, one_mul, ← mul_assoc, hzcen.comm r, mul_assoc, hzp, sub_self]

end MaximalQuotient

end DartLean.VRingStrongPiDescent
