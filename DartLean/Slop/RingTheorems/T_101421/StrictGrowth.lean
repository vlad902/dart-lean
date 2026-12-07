module

public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.RingTheorems.T_101421.RelativeCS
public import DartLean.Slop.Localization.HereditaryOre

@[expose] public section

/-! # Strict growth of product annihilators in the crossed hereditary-CS case -/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

/-- A left support can be taken inside any idempotent corner that fixes the element. -/
theorem exists_left_support_le_of_isLeftRickartRing (hR : IsLeftRickartRing R) {d a : R}
    (hd : IsIdempotentElem d) (hda : d * a = a) :
    ∃ p : R, IsIdempotentElem p ∧ d * p = p ∧ p * d = p ∧ p * a = a ∧
      ∀ x : R, x * a = 0 ↔ x * p = 0 := by
  obtain ⟨e, he, hann⟩ := hR a
  let q := 1 - e
  have hq : IsIdempotentElem q := he.one_sub
  have hqa : q * a = a := by
    change (1 - e) * a = a
    rw [sub_mul, one_mul, (hann e).mpr he.eq, sub_zero]
  have hqann (x : R) : x * a = 0 ↔ x * q = 0 := by
    rw [hann]
    change x * e = x ↔ x * (1 - e) = 0
    rw [mul_sub, mul_one, sub_eq_zero, eq_comm]
  have hdq : d * q = q := by
    have h := (hqann (1 - d)).mp (by rw [sub_mul, one_mul, hda, sub_self])
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h
  refine ⟨q * d, ?_, ?_, ?_, by rw [mul_assoc, hda, hqa], fun x => ?_⟩
  · change (q * d) * (q * d) = q * d
    rw [mul_assoc, ← mul_assoc d q d, hdq, ← mul_assoc, hq.eq]
  · rw [← mul_assoc, hdq]
  · rw [mul_assoc, hd.eq]
  · constructor
    · intro hx
      rw [← mul_assoc, (hqann x).mp hx, zero_mul]
    · intro hx
      exact (hqann x).mpr (by
        calc
          x * q = x * (q * d) * q := by rw [mul_assoc, mul_assoc q, hdq, hq.eq]
          _ = 0 := by rw [hx, zero_mul])

/-- In a right CS ring, an element generates an essential right ideal in its left support. -/
theorem isEssentialIn_span_op_of_left_support (hCS : IsCSRing Rᵐᵒᵖ) {p a : R}
    (hp : IsIdempotentElem p) (hpa : p * a = a)
    (hann : ∀ x : R, x * a = 0 ↔ x * p = 0) :
    IsEssentialIn (Ideal.span {op a}) (Ideal.span {op p}) := by
  have hp' : IsIdempotentElem (op p) := (congrArg op hp.eq : op (p * p) = op p)
  obtain ⟨q, hq, hqp, -, hess⟩ :=
    HereditaryCS.exists_cs_in_summand hCS hp' (DartLean.BezoutKasch.span_le_span_of_mul_eq (congrArg op hpa))
  have hqa := (TauCeti.mem_span_singleton_iff_mul_eq_self hq).mp
    (hess.le (Ideal.mem_span_singleton_self _))
  have hqpa : (1 - q.unop) * a = 0 := by
    rw [sub_mul, one_mul, show q.unop * a = a from congrArg unop hqa, sub_self]
  have hqp' : q.unop * p = p := by
    have h := (hann _).mp hqpa
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h
  have hqeq : q = op p := by
    exact unop_injective ((congrArg unop hqp).symm.trans hqp')
  simpa only [hqeq] using hess

/-- A singular edge between orthogonal corners lets the annihilator grow while the edge
continues to detect the product. -/
theorem exists_strict_cs_singular_product (hR : IsLeftHereditaryRing R)
    (hCS : IsCSRing Rᵐᵒᵖ) {d₁ d₂ z v : R}
    (hd₁ : IsIdempotentElem d₁) (hd₂ : IsIdempotentElem d₂)
    (h₁₂ : d₁ * d₂ = 0) (h₂₁ : d₂ * d₁ = 0)
    (hz : op z ∈ singularIdeal Rᵐᵒᵖ) (hz₂ : d₂ * z = z)
    (hv₁ : d₁ * v = v) (hzv : z * v ≠ 0) :
    ∃ t : R, z * (v * t) ≠ 0 ∧ ∃ x : R, x * v ≠ 0 ∧ x * (v * t) = 0 := by
  have hRick := isLeftRickartRing_of_isLeftHereditaryRing hR
  obtain ⟨e, he, hd₁e, hed₁, -, heann⟩ :=
    exists_left_support_le_of_isLeftRickartRing hRick hd₁ hv₁
  have he0 : e ≠ 0 := by
    intro h
    have hv0 : v = 0 := by simpa using (heann 1).mpr (by rw [h, mul_zero])
    exact hzv (by rw [hv0, mul_zero])
  have heop0 : op e ≠ 0 := fun h => he0 (congrArg unop h)
  have hE := (mem_singularIdeal.mp hz) (Ideal.span {op e})
    (fun h => heop0 (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨x', hx', hx'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  let x := x'.unop
  have hx0 : x ≠ 0 := fun h => hx'0 (unop_injective h)
  have hex : e * x = x := congrArg unop
    ((TauCeti.mem_span_singleton_iff_mul_eq_self (show IsIdempotentElem (op e) from
      (congrArg op he.eq : op (e * e) = op e))).mp hx'.2)
  have hzx : z * x = 0 := by
    have h : x' ∈ leftAnnihilator {op z} := hx'.1
    rw [mem_leftAnnihilator, Set.forall_mem_singleton] at h
    exact congrArg unop h
  obtain ⟨k, hk, hek, hke, hkx, hkann⟩ :=
    exists_left_support_le_of_isLeftRickartRing hRick he hex
  obtain ⟨f, hf, hd₂f, hfd₂, hfzv, hfann⟩ :=
    exists_left_support_le_of_isLeftRickartRing hRick hd₂ (show d₂ * (z * v) = z * v by
      rw [← mul_assoc, hz₂])
  have hkv : k * v ≠ 0 := fun h => by
    have hk0 : k = 0 := hke.symm.trans ((heann k).mp h)
    exact hx0 (by rw [← hkx, hk0, zero_mul])
  have hf0 : f ≠ 0 := fun h => hzv (by rw [← hfzv, h, zero_mul])
  have hzk : z * k = 0 := (hkann z).mp hzx
  have hkd₁ : k * d₁ = k := by rw [← hke, mul_assoc, hed₁, hke]
  have hd₁k : d₁ * k = k := by rw [← hek, ← mul_assoc, hd₁e, hek]
  have hkf : k * f = 0 := by rw [← hkd₁, ← hd₂f, mul_assoc k, ← mul_assoc d₁, h₁₂,
    zero_mul, mul_zero]
  have hfk : f * k = 0 := by rw [← hfd₂, ← hd₁k, mul_assoc f, ← mul_assoc d₂, h₂₁,
    zero_mul, mul_zero]
  have hkz : k * z = 0 := by rw [← hkd₁, ← hz₂, mul_assoc k, ← mul_assoc d₁, h₁₂,
    zero_mul, mul_zero]
  let a := (k + z) * v
  let p := k + f
  have hp : IsIdempotentElem p := by
    change (k + f) * (k + f) = k + f
    rw [add_mul, mul_add, mul_add, hk.eq, hf.eq, hkf, hfk, add_zero, zero_add]
  have hann : ∀ b : R, b * a = 0 ↔ b * p = 0 := by
    intro b
    have hsplit : b * a = 0 ↔ b * k = 0 ∧ b * f = 0 := by
      constructor
      · intro hb
        have hr := (heann (b * (k + z))).mp (by simpa [a, mul_assoc] using hb)
        have hrk := congrArg (fun y => y * k) hr
        have hbk : b * k = 0 := by
          simpa only [mul_assoc, hek, add_mul, hk.eq, hzk, add_zero, zero_mul] using hrk
        refine ⟨hbk, (hfann b).mp ?_⟩
        simpa only [a, ← mul_assoc, mul_add, hbk, zero_add] using hb
      · rintro ⟨hbk, hbf⟩
        change b * ((k + z) * v) = 0
        rw [← mul_assoc, mul_add, hbk, zero_add, mul_assoc, (hfann b).mpr hbf]
    rw [hsplit]
    constructor
    · rintro ⟨hbk, hbf⟩
      change b * (k + f) = 0
      rw [mul_add, hbk, hbf, zero_add]
    · intro hb
      change b * (k + f) = 0 at hb
      constructor
      · simpa only [mul_assoc, add_mul, hk.eq, hfk, add_zero, zero_mul] using
          congrArg (fun y => y * k) hb
      · simpa only [mul_assoc, add_mul, hkf, hf.eq, zero_add, zero_mul] using
          congrArg (fun y => y * f) hb
  have hpa : p * a = a := by
    have h := (hann (1 - p)).mpr (by rw [sub_mul, one_mul, hp.eq, sub_self])
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h
  have hess := isEssentialIn_span_op_of_left_support hCS hp hpa hann
  have hfp : p * f = f := by change (k + f) * f = f; rw [add_mul, hkf, hf.eq, zero_add]
  have hopP : IsIdempotentElem (op p) := (congrArg op hp.eq : op (p * p) = op p)
  have hfop0 : op f ≠ 0 := fun h => hf0 (congrArg unop h)
  have hmeet := hess.2 (Ideal.span {op f})
    (DartLean.BezoutKasch.span_le_span_of_mul_eq (congrArg op hfp))
    (fun h => hfop0 (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
  obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton'.mp hy.1
  let t := t'.unop
  have ht : a * t = y.unop := congrArg unop ht'
  have hyf : f * y.unop = y.unop := congrArg unop
    ((TauCeti.mem_span_singleton_iff_mul_eq_self (show IsIdempotentElem (op f) from
      (congrArg op hf.eq : op (f * f) = op f))).mp hy.2)
  have hkY : k * y.unop = 0 := by
    calc
      k * y.unop = k * (f * y.unop) := by rw [hyf]
      _ = 0 := by rw [← mul_assoc, hkf, zero_mul]
  have hkvt : k * (v * t) = 0 := by
    rw [← ht] at hkY
    simpa only [a, ← mul_assoc, mul_add, hk.eq, hkz, add_zero] using hkY
  refine ⟨t, fun h => hy0 (unop_injective ?_), k, hkv, hkvt⟩
  calc
    y.unop = a * t := ht.symm
    _ = 0 := by
      change ((k + z) * v) * t = 0
      rw [mul_assoc, add_mul, hkvt, h, zero_add]

end DartLean
