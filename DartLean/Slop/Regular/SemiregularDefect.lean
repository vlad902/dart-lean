module

public import DartLean.Slop.Regular.Semiregular
public import DartLean.Slop.RingTheorems.T_132

import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Defect blocks in semiregular rings

An element can be reduced to complementary idempotent blocks by lifting a
partial inverse from the Jacobson quotient. The remaining block lies in the
radical. For a non-zero-divisor, multiplication by that block is injective
on the corresponding left and right summands.
-/

namespace DartLean.SemiregularDefect

variable {R : Type*} [Ring R]
local notation "J" => Ring.jacobson R
local notation "B" => R ⧸ J
local notation "π" => Ideal.Quotient.mk J

private theorem unit_of_quotient_inv {a b : R}
    (h₁ : π a * π b = 1) (h₂ : π b * π a = 1) : IsUnit a := by
  apply isUnit_of_mul_sub_one_mem_jacobson (v := b)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, h₁, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, h₂, sub_self]

/-- Inverting the two complementary Peirce blocks modulo the radical gives an actual
partial inverse between those blocks. -/
theorem exists_partial_inv {E F d v : R}
    (hE : IsIdempotentElem E) (hF : IsIdempotentElem F)
    (hFd : F * d = d) (hdE : d * E = d) (hEv : E * v = v) (hvF : v * F = v)
    (h₁ : π v * π d = π E) (h₂ : π d * π v = π F) :
    ∃ w : R, E * w = w ∧ w * F = w ∧ w * d = E ∧ d * w = F := by
  let a := v * d + (1 - E)
  let b := d * v + (1 - F)
  have ha : π a = 1 := by simp [a, h₁]
  have hb : π b = 1 := by simp [b, h₂]
  obtain ⟨i, hi⟩ := (unit_of_quotient_inv (a := a) (b := 1)
    (by simp [ha]) (by simp [ha])).exists_left_inv
  obtain ⟨j, hj⟩ := (unit_of_quotient_inv (a := b) (b := 1)
    (by simp [hb]) (by simp [hb])).exists_right_inv
  let l := E * i * v
  let r := v * j * F
  have hal : a * E = v * d := by
    simp only [a, add_mul, mul_assoc v, hdE, sub_mul, one_mul, hE.eq, sub_self, add_zero]
  have hbr : F * b = d * v := by
    simp only [b, mul_add, ← mul_assoc F d, hFd, mul_sub, mul_one, hF.eq, sub_self, add_zero]
  have hl : l * d = E := by
    calc
      _ = E * (i * (a * E)) := by simp only [l, hal, mul_assoc]
      _ = E := by rw [← mul_assoc i, hi, one_mul, hE.eq]
  have hr : d * r = F := by
    calc
      _ = ((F * b) * j) * F := by simp only [r, hbr, mul_assoc]
      _ = F := by rw [mul_assoc F, hj, mul_one, hF.eq]
  have hlF : l * F = l := by simp only [l, mul_assoc, hvF]
  have hlE : E * l = l := by simp only [l, ← mul_assoc, hE.eq]
  have hrE : E * r = r := by simp only [r, ← mul_assoc, hEv]
  have hEq : l = r := by rw [← hlF, ← hr, ← mul_assoc, hl, hrE]
  exact ⟨l, hlE, hlF, hl, by rw [hEq, hr]⟩

/-- A semiregular ring element has a radical defect between idempotent summands. -/
theorem regular_defect (h50 : P_50 R) (s : R) :
    ∃ e f h : R, IsIdempotentElem e ∧ IsIdempotentElem f ∧ h ∈ J ∧
      f * h = h ∧ h * e = h ∧
      (s ∈ nonZeroDivisors R →
        (∀ x : R, e * x = x → h * x = 0 → x = 0) ∧
        (∀ y : R, y * f = y → y * h = 0 → y = 0)) ∧
      (e = 0 → f = 0 → IsUnit s) := by
  obtain ⟨b₀, hb₀⟩ := h50.2 (π s)
  let a := π s
  let b := b₀ * a * b₀
  have ha : a * b * a = a := by
    change (π s) * (b₀ * (π s) * b₀) * (π s) = π s
    calc
      _ = (π s * b₀ * π s) * b₀ * π s := by noncomm_ring
      _ = _ := by rw [← hb₀, ← hb₀]
  have hba : IsIdempotentElem (b * a) := by
    change (b * a) * (b * a) = b * a
    rw [mul_assoc b, ← mul_assoc a, ha]
  have hab : IsIdempotentElem (a * b) := by
    change (a * b) * (a * b) = a * b
    rw [← mul_assoc, ha]
  obtain ⟨e, he, hpe⟩ := (T_132.mp h50).1 _ hba.one_sub
  obtain ⟨f, hf, hpf⟩ := (T_132.mp h50).1 _ hab.one_sub
  let E := 1 - e
  let F := 1 - f
  have hE : IsIdempotentElem E := he.one_sub
  have hF : IsIdempotentElem F := hf.one_sub
  have hπE : π E = b * a := by simp [E, hpe]
  have hπF : π F = a * b := by simp [F, hpf]
  have hse : π s * π e = 0 := by
    rw [hpe]
    change a * (1 - b * a) = 0
    rw [mul_sub, mul_one, ← mul_assoc, ha, sub_self]
  have hfs : π f * π s = 0 := by
    rw [hpf]
    change (1 - a * b) * a = 0
    rw [sub_mul, one_mul, ha, sub_self]
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective b
  let d := F * s * E
  let v := E * b' * F
  have hπd : π d = a := by
    simp only [d, map_mul, hπF, hπE]
    change (a * b) * a * (b * a) = a
    rw [ha, ← mul_assoc, ha]
  have hbb : b * a * b = b := by
    change b₀ * a * b₀ * a * (b₀ * a * b₀) = b₀ * a * b₀
    have hh : a * b₀ * a = a := hb₀.symm
    calc
      _ = b₀ * (a * b₀ * a) * b₀ * a * b₀ := by noncomm_ring
      _ = b₀ * a * b₀ * a * b₀ := by rw [hh]
      _ = b₀ * (a * b₀ * a) * b₀ := by noncomm_ring
      _ = _ := by rw [hh]
  have hπv : π v = b := by
    simp only [v, map_mul, hπE, hπF, hb', hbb]
    rw [← mul_assoc, hbb]
  obtain ⟨w, hEw, hwF, hwd, hdw⟩ := exists_partial_inv (d := d) (v := v) hE hF
    (by dsimp [d]; rw [← mul_assoc, ← mul_assoc, hF.eq])
    (by dsimp [d]; rw [mul_assoc, hE.eq])
    (by dsimp [v]; rw [← mul_assoc, ← mul_assoc, hE.eq])
    (by dsimp [v]; rw [mul_assoc, hF.eq])
    (by rw [hπv, hπd, hπE]) (by rw [hπd, hπv, hπF])
  let k := f * s * E
  let l := F * s * e
  let h := f * s * e - k * w * l
  have hfh : f * h = h := by
    dsimp [h, k]; rw [mul_sub]
    simp only [← mul_assoc, hf.eq]
  have hhe : h * e = h := by
    dsimp [h, l]; rw [sub_mul]
    simp only [mul_assoc, he.eq]
  have hj : h ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [h, k, map_mul, hfs]
  refine ⟨e, f, h, he, hf, hj, hfh, hhe, ?_, ?_⟩
  · intro hs
    -- Subtract the complementary component of a putative defect kernel vector.
    have ef0 : e * E = 0 := by dsimp [E]; rw [mul_sub, mul_one, he.eq, sub_self]
    have ff0 : F * f = 0 := by dsimp [F]; rw [sub_mul, one_mul, hf.eq, sub_self]
    have hd : s * w = k * w + F := by
      have hd' : F * (s * w) = F := by
        calc
          _ = d * w := by simp only [d, mul_assoc, hEw]
          _ = _ := hdw
      have hk' : f * (s * w) = k * w := by simp only [k, mul_assoc, hEw]
      dsimp [F] at hd'
      rw [sub_mul, one_mul, hk', sub_eq_iff_eq_add] at hd'
      rw [hd', add_comm]
    have hw' : w * s = w * l + E := by
      have hw'' : w * (s * E) = E := by
        calc
          _ = w * d := by simp only [d, mul_assoc, ← mul_assoc w F, hwF]
          _ = _ := hwd
      have hl' : w * (s * e) = w * l := by simp only [l, ← mul_assoc, hwF]
      dsimp [E] at hw''
      simp only [mul_sub, mul_one, hl', sub_eq_iff_eq_add] at hw''
      rw [hw'', add_comm]
    have hident : s * (e - w * l) = h := by
      rw [mul_sub, ← mul_assoc, hd, add_mul]
      have hFl : F * l = l := by dsimp [l]; rw [← mul_assoc, ← mul_assoc, hF.eq]
      rw [hFl]
      dsimp [h, l, F]
      noncomm_ring
    have hident' : (f - k * w) * s = h := by
      rw [sub_mul, mul_assoc, hw', mul_add]
      have hkE : k * E = k := by dsimp [k]; rw [mul_assoc, hE.eq]
      rw [hkE]
      dsimp [h, k, E]
      noncomm_ring
    constructor
    · intro x hex hh
      have hz : (e - w * l) * x = 0 := by
        apply (mem_nonZeroDivisors_iff.mp hs).1
        rwa [← mul_assoc, hident]
      have hew : e * w = 0 := by rw [← hEw, ← mul_assoc, ef0, zero_mul]
      have hproj : e * (e - w * l) = e := by rw [mul_sub, he.eq, ← mul_assoc, hew, zero_mul, sub_zero]
      have hzero := congrArg (e * ·) hz
      rwa [← mul_assoc, hproj, hex, mul_zero] at hzero
    · intro y hyf hh
      have hz : y * (f - k * w) = 0 := by
        apply (mem_nonZeroDivisors_iff.mp hs).2
        rwa [mul_assoc, hident']
      have hwf : w * f = 0 := by rw [← hwF, mul_assoc, ff0, mul_zero]
      have hproj : (f - k * w) * f = f := by rw [sub_mul, hf.eq, mul_assoc, hwf, mul_zero, sub_zero]
      have hzero := congrArg (· * f) hz
      rwa [mul_assoc, hproj, hyf, zero_mul] at hzero
  · intro he₀ hf₀
    have h₁ : π s * π b' = 1 := by
      rw [hb']
      have hh := hpf
      rw [hf₀, map_zero, eq_comm, sub_eq_zero] at hh
      exact hh.symm
    have h₂ : π b' * π s = 1 := by
      rw [hb']
      have hh := hpe
      rw [he₀, map_zero, eq_comm, sub_eq_zero] at hh
      exact hh.symm
    exact unit_of_quotient_inv h₁ h₂

end DartLean.SemiregularDefect
