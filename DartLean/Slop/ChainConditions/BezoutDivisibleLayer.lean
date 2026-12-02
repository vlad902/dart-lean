module

public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! # Cyclicity of a divisible layer under ACC on principal right ideals

Use maximal principal right ideals to choose roots. For a fixed lift of a nonunit of the
domain quotient, maximality first forces every element under a cyclic generator with a
nonzero quotient annihilator. A second maximality argument puts every such generator
in a single cyclic submodule, since one can add an annihilated element to a root.
-/

namespace DartLean.BezoutDivisibleLayer

open MulOpposite

variable {R S : Type*} [Ring R] [Ring S]

private def principalRight (a : R) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
  ⟨Ideal.span {op a}, ⟨op a, rfl⟩⟩

private theorem principalRight_le {a b : R} : principalRight a ≤ principalRight b ↔
    ∃ r : R, a = b * r := by
  change Ideal.span ({op a} : Set Rᵐᵒᵖ) ≤ Ideal.span {op b} ↔ _
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change op a ∈ (Ideal.span ({op b} : Set Rᵐᵒᵖ)) ↔ _
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.unop, (congrArg unop hr).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨op r, (op_mul _ _).symm⟩

/-- A two-sided ideal divisible on the right by all elements with nonzero image is cyclic on
the right if one such element has image without a left inverse. -/
theorem exists_generator (f : R →+* S) (hacc : P_88.right R) (U : Ideal R) [U.IsTwoSided]
    (hd : ∃ d : R, f d ≠ 0 ∧ ∀ r : S, r * f d ≠ 1)
    (hdiv : ∀ t : R, f t ≠ 0 → ∀ u ∈ U, ∃ v ∈ U, u = v * t) :
    ∃ a ∈ U, ∀ u ∈ U, ∃ r : R, u = a * r := by
  classical
  obtain ⟨d, hd0, hd⟩ := hd
  let G : Set {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    {I | ∃ a ∈ U, I = principalRight a}
  have cover (u : R) (hu : u ∈ U) :
      ∃ v ∈ U, (∃ r, u = v * r) ∧ ∃ t, f t ≠ 0 ∧ v * t = 0 := by
    let H : Set {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := {I | I ∈ G ∧ principalRight u ≤ I}
    obtain ⟨I, ⟨⟨a, ha, rfl⟩, hua⟩, hmax⟩ :=
      hacc.has_min H ⟨principalRight u, ⟨⟨u, hu, rfl⟩, le_rfl⟩⟩
    obtain ⟨b, hb, hab⟩ := hdiv d hd0 a ha
    have hab' : principalRight a ≤ principalRight b := principalRight_le.mpr ⟨d, hab⟩
    have heq : principalRight a = principalRight b :=
      hab'.lt_or_eq.resolve_left (hmax _ ⟨⟨b, hb, rfl⟩, hua.trans hab'⟩)
    obtain ⟨r, hr⟩ := principalRight_le.mp heq.ge
    refine ⟨a, ha, principalRight_le.mp hua, 1 - r * d, ?_, ?_⟩
    · simp only [map_sub, map_one, map_mul, sub_ne_zero, ne_eq, eq_comm (a := (1 : S))]
      exact hd (f r)
    · rw [mul_sub, mul_one, ← mul_assoc, ← hr, ← hab, sub_self]
  obtain ⟨I, ⟨a, ha, rfl⟩, hmax⟩ := hacc.has_min G
    ⟨principalRight 0, 0, U.zero_mem, rfl⟩
  have hkill (v : R) (hv : v ∈ U) (t : R) (ht : f t ≠ 0) (hvt : v * t = 0) :
      ∃ r : R, v = a * r := by
    obtain ⟨b, hb, hab⟩ := hdiv t ht a ha
    have hub : principalRight a ≤ principalRight b := principalRight_le.mpr ⟨t, hab⟩
    have hsum : a = (b + v) * t := by rw [add_mul, hvt, add_zero, ← hab]
    have hus : principalRight a ≤ principalRight (b + v) := principalRight_le.mpr ⟨t, hsum⟩
    have heb := hub.lt_or_eq.resolve_left (hmax _ ⟨b, hb, rfl⟩)
    have hes := hus.lt_or_eq.resolve_left (hmax _ ⟨b + v, U.add_mem hb hv, rfl⟩)
    obtain ⟨p, hp⟩ := principalRight_le.mp heb.ge
    obtain ⟨q, hq⟩ := principalRight_le.mp hes.ge
    exact ⟨q - p, by rw [mul_sub, ← hp, ← hq]; abel⟩
  refine ⟨a, ha, fun u hu => ?_⟩
  obtain ⟨v, hv, ⟨r, hr⟩, t, ht, hvt⟩ := cover u hu
  obtain ⟨s, hs⟩ := hkill v hv t ht hvt
  exact ⟨s * r, by rw [hr, hs, mul_assoc]⟩

end DartLean.BezoutDivisibleLayer
