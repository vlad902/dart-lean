module

public import DartLean.Slop.Injectivity.PInjective
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

@[expose] public section

/-! # Idealization of a total subring of a division ring -/

namespace DartLean.R102239.Idealization

open MulOpposite TrivSqZeroExt
open Submodule.Quotient

variable {Q : Type*} [DivisionRing Q] (V : Subring Q)

instance : Module Vᵐᵒᵖ Q := Module.compHom Q V.subtype.op

def leftSubmodule : Submodule V Q :=
  { V.toAddSubgroup with smul_mem' := fun a _ h => V.mul_mem a.property h }

def rightSubmodule : Submodule Vᵐᵒᵖ Q :=
  { V.toAddSubgroup with smul_mem' := fun a _ h => V.mul_mem h a.unop.property }

abbrev M := Q ⧸ leftSubmodule V

instance : Module Vᵐᵒᵖ (M V) :=
  inferInstanceAs (Module Vᵐᵒᵖ (Q ⧸ rightSubmodule V))

/-- Shortcut: otherwise the generic quotient action is tried first, and its search for
`SMul Vᵐᵒᵖ V` fails only after an expensive exploration of `Q`. -/
instance : SMul Vᵐᵒᵖ (M V) :=
  (inferInstance : Module Vᵐᵒᵖ (M V)).toSMul

def cls (q : Q) : M V := mk q

@[simp] theorem cls_zero : cls V 0 = 0 := rfl
@[simp] theorem cls_add (q p : Q) : cls V (q + p) = cls V q + cls V p := rfl
@[simp] theorem cls_sub (q p : Q) : cls V (q - p) = cls V q - cls V p := rfl

theorem cls_eq_zero (q : Q) : cls V q = 0 ↔ q ∈ V := mk_eq_zero _

theorem cls_eq (q p : Q) : cls V q = cls V p ↔ q - p ∈ V := Submodule.Quotient.eq _

theorem cls_surjective : Function.Surjective (cls V) := mk_surjective _

theorem smul_cls (a : V) (q : Q) : a • cls V q = cls V ((a : Q) * q) := rfl

theorem op_smul_cls (a : V) (q : Q) : op a • cls V q = cls V (q * a) := rfl

instance : SMulCommClass V Vᵐᵒᵖ (M V) where
  smul_comm a b m := by
    obtain ⟨q, rfl⟩ := cls_surjective V m
    rw [← op_unop b, op_smul_cls, smul_cls, smul_cls, op_smul_cls, mul_assoc]

abbrev C := TrivSqZeroExt V (M V)

def pair (a : V) (q : Q) : C V := (a, cls V q)

@[simp] theorem fst_pair (a : V) (q : Q) : fst (pair V a q) = a := rfl
@[simp] theorem snd_pair (a : V) (q : Q) : snd (pair V a q) = cls V q := rfl

theorem pair_surjective (x : C V) : ∃ a q, pair V a q = x := by
  obtain ⟨q, hq⟩ := cls_surjective V x.snd
  exact ⟨x.fst, q, TrivSqZeroExt.ext rfl hq⟩

theorem pair_mul (a b : V) (q p : Q) :
    pair V a q * pair V b p = pair V (a * b) ((a : Q) * p + q * b) := rfl

@[simp] theorem pair_zero : pair V 0 0 = 0 := rfl

private theorem coe_ne_zero {a : V} (ha : a ≠ 0) : (a : Q) ≠ 0 :=
  fun h => ha (Subtype.ext h)

private theorem left_mul_of_fst_ne_zero {a b : V} (ha : a ≠ 0)
    (q p : Q) (c : V) (hc : b = c * a) :
    ∃ z, pair V b p = z * pair V a q := by
  refine ⟨pair V c ((p - (c : Q) * q) * (a : Q)⁻¹), ?_⟩
  rw [pair_mul, hc, mul_assoc, inv_mul_cancel₀ (coe_ne_zero V ha), mul_one,
    add_sub_cancel]

private theorem left_comparable_base (ht : ∀ q : Q, q ∈ V ∨ q⁻¹ ∈ V)
    {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ c : V, a = c * b) ∨ ∃ c : V, b = c * a := by
  rcases ht ((a : Q) * (b : Q)⁻¹) with h | h
  · exact Or.inl ⟨⟨_, h⟩, Subtype.ext (by
      change (a : Q) = ((a : Q) * (b : Q)⁻¹) * (b : Q)
      rw [mul_assoc, inv_mul_cancel₀ (coe_ne_zero V hb), mul_one])⟩
  · rw [mul_inv_rev, inv_inv] at h
    exact Or.inr ⟨⟨_, h⟩, Subtype.ext (by
      change (b : Q) = ((b : Q) * (a : Q)⁻¹) * (a : Q)
      rw [mul_assoc, inv_mul_cancel₀ (coe_ne_zero V ha), mul_one])⟩

theorem left_comparable (ht : ∀ q : Q, q ∈ V ∨ q⁻¹ ∈ V) (x y : C V) :
    (∃ z, x = z * y) ∨ ∃ z, y = z * x := by
  obtain ⟨a, q, rfl⟩ := pair_surjective V x
  obtain ⟨b, p, rfl⟩ := pair_surjective V y
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hq : q = 0
      · exact Or.inl ⟨0, by simp [hq]⟩
      by_cases hp : p = 0
      · exact Or.inr ⟨0, by simp [hp]⟩
      rcases ht (q * p⁻¹) with h | h
      · refine Or.inl ⟨pair V ⟨_, h⟩ 0, ?_⟩
        rw [pair_mul]
        change pair V 0 q = pair V (⟨q * p⁻¹, h⟩ * 0)
          ((q * p⁻¹) * p + 0 * (0 : Q))
        rw [mul_zero, zero_mul, add_zero, mul_assoc, inv_mul_cancel₀ hp, mul_one]
      · rw [mul_inv_rev, inv_inv] at h
        refine Or.inr ⟨pair V ⟨_, h⟩ 0, ?_⟩
        rw [pair_mul]
        change pair V 0 p = pair V (⟨p * q⁻¹, h⟩ * 0)
          ((p * q⁻¹) * q + 0 * (0 : Q))
        rw [mul_zero, zero_mul, add_zero, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    · exact Or.inl (left_mul_of_fst_ne_zero V hb p q 0 (zero_mul b).symm)
  · by_cases hb : b = 0
    · subst b
      exact Or.inr (left_mul_of_fst_ne_zero V ha q p 0 (zero_mul a).symm)
    · rcases left_comparable_base V ht ha hb with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl (left_mul_of_fst_ne_zero V hb p q c hc)
      · exact Or.inr (left_mul_of_fst_ne_zero V ha q p c hc)

theorem principal_injective_left (ht : ∀ q : Q, q ∈ V ∨ q⁻¹ ∈ V) :
    P_95.left (C V) := by
  apply (P_95_iff _).mpr
  intro x y
  obtain ⟨a, q, rfl⟩ := pair_surjective V x
  obtain ⟨b, p, rfl⟩ := pair_surjective V y
  intro h
  by_cases ha : a = 0
  · subst a
    by_cases hq : q ∈ V
    · have hx : pair V 0 q = 0 :=
        TrivSqZeroExt.ext rfl ((cls_eq_zero V q).mpr hq)
      exact ⟨0, by simpa [hx] using h 1 (by simp [hx])⟩
    · have hq0 : q ≠ 0 := fun h0 => hq (h0 ▸ V.zero_mem)
      let u : V := ⟨q⁻¹, (ht q).resolve_left hq⟩
      have hu : pair V u 0 * pair V 0 q = 0 := by
        rw [pair_mul]
        apply TrivSqZeroExt.ext
        · simp
        · change cls V (q⁻¹ * q + 0 * (0 : Q)) = 0
          rw [zero_mul, add_zero, inv_mul_cancel₀ hq0, cls_eq_zero]
          exact V.one_mem
      have hy := h _ hu
      rw [pair_mul] at hy
      have hb : b = 0 := by
        have hfst : u * b = 0 := congrArg fst hy
        exact (mul_eq_zero.mp hfst).resolve_left (fun hu0 =>
          (inv_ne_zero hq0) (congrArg Subtype.val hu0))
      subst b
      have hz : q⁻¹ * p ∈ V := by
        have hs : cls V (q⁻¹ * p + 0 * (0 : Q)) = 0 := congrArg snd hy
        simpa [cls_eq_zero] using hs
      refine ⟨pair V ⟨_, hz⟩ 0, ?_⟩
      rw [pair_mul]
      change pair V 0 p = pair V (0 * ⟨q⁻¹ * p, hz⟩) ((0 : Q) * 0 + q * (q⁻¹ * p))
      rw [zero_mul, zero_mul, zero_add, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  · have ha' := coe_ne_zero V ha
    have hu : pair V 0 ((a : Q)⁻¹) * pair V a q = 0 := by
      rw [pair_mul]
      apply TrivSqZeroExt.ext
      · simp
      · change cls V ((0 : Q) * q + (a : Q)⁻¹ * a) = 0
        rw [zero_mul, zero_add, inv_mul_cancel₀ ha', cls_eq_zero]
        exact V.one_mem
    have hy := h _ hu
    rw [pair_mul] at hy
    have hz : (a : Q)⁻¹ * b ∈ V := by
      have hs : cls V ((0 : Q) * p + (a : Q)⁻¹ * b) = 0 := congrArg snd hy
      simpa [cls_eq_zero] using hs
    let z : V := ⟨_, hz⟩
    refine ⟨pair V z ((a : Q)⁻¹ * (p - q * z)), ?_⟩
    rw [pair_mul]
    apply TrivSqZeroExt.ext
    · apply Subtype.ext
      change (b : Q) = (a : Q) * ((a : Q)⁻¹ * b)
      rw [← mul_assoc, mul_inv_cancel₀ ha', one_mul]
    · change cls V p = cls V ((a : Q) * ((a : Q)⁻¹ * (p - q * z)) + q * z)
      rw [← mul_assoc, mul_inv_cancel₀ ha', one_mul, sub_add_cancel]

theorem principal_injective_right (ht : ∀ q : Q, q ∈ V ∨ q⁻¹ ∈ V) :
    P_95.right (C V) := by
  apply (P_95_iff (C V)ᵐᵒᵖ).mpr
  intro x y
  obtain ⟨a, q, hx⟩ := pair_surjective V x.unop
  obtain ⟨b, p, hy⟩ := pair_surjective V y.unop
  have hx' : x = op (pair V a q) := unop_injective hx.symm
  have hy' : y = op (pair V b p) := unop_injective hy.symm
  subst x y
  intro h
  have hann (u : C V) (hu : pair V a q * u = 0) : pair V b p * u = 0 :=
    congrArg unop (h (op u) (congrArg op hu))
  suffices ∃ z, pair V b p = z * pair V a q by
    obtain ⟨z, hz⟩ := this
    exact ⟨op z, congrArg op hz⟩
  by_cases ha : a = 0
  · subst a
    by_cases hq : q ∈ V
    · have hx : pair V 0 q = 0 :=
        TrivSqZeroExt.ext rfl ((cls_eq_zero V q).mpr hq)
      exact ⟨0, by simpa [hx] using hann 1 (by simp [hx])⟩
    · have hq0 : q ≠ 0 := fun h0 => hq (h0 ▸ V.zero_mem)
      let u : V := ⟨q⁻¹, (ht q).resolve_left hq⟩
      have hu : pair V 0 q * pair V u 0 = 0 := by
        rw [pair_mul]
        apply TrivSqZeroExt.ext
        · simp
        · change cls V ((0 : Q) * 0 + q * q⁻¹) = 0
          rw [zero_mul, zero_add, mul_inv_cancel₀ hq0, cls_eq_zero]
          exact V.one_mem
      have hy := hann _ hu
      rw [pair_mul] at hy
      have hb : b = 0 := by
        have hfst : b * u = 0 := congrArg fst hy
        exact (mul_eq_zero.mp hfst).resolve_right (fun hu0 =>
          (inv_ne_zero hq0) (congrArg Subtype.val hu0))
      subst b
      have hz : p * q⁻¹ ∈ V := by
        have hs : cls V ((0 : Q) * 0 + p * q⁻¹) = 0 := congrArg snd hy
        simpa [cls_eq_zero] using hs
      refine ⟨pair V ⟨_, hz⟩ 0, ?_⟩
      rw [pair_mul]
      change pair V 0 p = pair V (⟨p * q⁻¹, hz⟩ * 0) ((p * q⁻¹) * q + 0 * (0 : Q))
      rw [mul_zero, zero_mul, add_zero, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  · have ha' := coe_ne_zero V ha
    have hu : pair V a q * pair V 0 ((a : Q)⁻¹) = 0 := by
      rw [pair_mul]
      apply TrivSqZeroExt.ext
      · simp
      · change cls V ((a : Q) * (a : Q)⁻¹ + q * 0) = 0
        rw [mul_zero, add_zero, mul_inv_cancel₀ ha', cls_eq_zero]
        exact V.one_mem
    have hy := hann _ hu
    rw [pair_mul] at hy
    have hz : (b : Q) * (a : Q)⁻¹ ∈ V := by
      have hs : cls V ((b : Q) * (a : Q)⁻¹ + p * 0) = 0 := congrArg snd hy
      simpa [cls_eq_zero] using hs
    let z : V := ⟨_, hz⟩
    apply left_mul_of_fst_ne_zero V ha q p z
    apply Subtype.ext
    change (b : Q) = ((b : Q) * (a : Q)⁻¹) * a
    rw [mul_assoc, inv_mul_cancel₀ ha', mul_one]

end DartLean.R102239.Idealization
