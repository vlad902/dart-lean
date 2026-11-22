module

public import DartLean.Slop.Distributive.UniserialNoetherian
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100813` — left uniserial ∧ right ACCP ⟹ left principal ideal ring

**Proof.**  Elementary; no literature source is known.  Let `R` be a nontrivial left chain ring (`P_76.left`); it is
local (`T_71`), and the non-units are its maximal ideal.

* **(K)** If `S ⊆ R` is such that every nonzero `a ∈ S` is `a = b c` with `b ∈ S` and `c` a
  non-unit, then `S ⊆ {0}` by right ACCP (`P_88.right`): take `a R` maximal among the `a R`,
  `0 ≠ a ∈ S`; then `a R ⊆ b R`, so `b = a r`, `b = b (c r)`, and `1 - c r` a unit forces `b = 0`.
* If every non-unit is a product of two non-units, (K) with `S` = non-units makes `R` a division
  ring.  Otherwise pick a non-unit `x` that is not such a product; comparing `R a` and `R x` shows
  every non-unit is in `R x`.
* If `a ≠ 0` lies outside `P = ⋂ R xⁿ`, the last `k` with `a ∈ R xᵏ` gives `a = u xᵏ` with `u` a
  unit.  If `0 ≠ p ∈ P`, write `p = s x`; were `s ∉ P`, `s = v xʲ` and `p = w x^{j+2}` would give
  `(v - w x) x^{j+1} = 0`, so `x^{j+1} = 0` and `p = 0`.  Hence `s ∈ P`, and (K) gives `P = 0`.
* So every nonzero element is `u xᵏ` with `u` a unit, and every nonzero left ideal is `R xᵏ` for
  the least `k` that occurs in it.

No Nontrivial hypothesis is needed (the zero ring is a principal ideal ring).
-/

namespace ChainACCP

open MulOpposite UniserialNoeth

variable {R : Type u} [Ring R]

/-- If every nonzero element is a unit times a power of `p`, every left ideal is principal. -/
theorem isPrincipalIdealRing_of_forall_eq_unit_mul_pow {p : R}
    (hp : ∀ a : R, a ≠ 0 → ∃ k : ℕ, ∃ w : R, IsUnit w ∧ a = w * p ^ k) :
    IsPrincipalIdealRing R := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hex : ∃ k, ∃ x ∈ I, x ≠ 0 ∧ ∃ w, IsUnit w ∧ x = w * p ^ k := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨k, w, hw, hxw⟩ := hp x hx0
    exact ⟨k, x, hxI, hx0, w, hw, hxw⟩
  obtain ⟨x, hxI, -, w, hw, hxw⟩ := Nat.find_spec hex
  have hpk : p ^ Nat.find hex ∈ I := by
    obtain ⟨w, rfl⟩ := hw
    have : p ^ Nat.find hex = ↑w⁻¹ * x := by rw [hxw, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact I.mul_mem_left _ hxI
  refine ⟨⟨p ^ Nat.find hex, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hpk)⟩⟩
  intro y hyI
  change y ∈ Ideal.span {p ^ Nat.find hex}
  by_cases hy0 : y = 0
  · rw [hy0]; exact zero_mem _
  obtain ⟨m, w', hw', hyw⟩ := hp y hy0
  have hkm : Nat.find hex ≤ m := Nat.find_min' hex ⟨y, hyI, hy0, w', hw', hyw⟩
  rw [Ideal.mem_span_singleton']
  exact ⟨w' * p ^ (m - Nat.find hex), by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkm, hyw]⟩

variable [IsLocalRing R]

/-- **(K)**: under right ACCP, a set `S` in which every nonzero element is `b c` with `b ∈ S`
and `c` a non-unit contains no nonzero element. -/
theorem eq_zero_of_forall_eq_mul (hacc : P_88.right R) {S : Set R}
    (hS : ∀ a ∈ S, a ≠ 0 → ∃ b ∈ S, ∃ c : R, ¬IsUnit c ∧ a = b * c) {a : R} (ha : a ∈ S) :
    a = 0 := by
  by_contra ha0
  have : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := hacc
  obtain ⟨M, ⟨a', ha'S, ha'0, hM⟩, hmax⟩ :=
    (wellFounded_gt (α := {I : Ideal Rᵐᵒᵖ // I.IsPrincipal})).has_min
      {P | ∃ a ∈ S, a ≠ 0 ∧ P.val = Ideal.span {op a}}
      ⟨⟨Ideal.span {op a}, ⟨op a, rfl⟩⟩, a, ha, ha0, rfl⟩
  obtain ⟨b, hbS, c, hc, hab⟩ := hS a' ha'S ha'0
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha'0 (by rw [hab, zero_mul])
  let N : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := ⟨Ideal.span {op b}, ⟨op b, rfl⟩⟩
  have hle : M ≤ N := by
    change M.val ≤ Ideal.span {op b}
    rw [hM, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨op c, by rw [hab, op_mul]⟩
  have hNM : N ≤ M := by
    by_contra h
    exact hmax N ⟨b, hbS, hb0, rfl⟩ (lt_of_le_not_ge hle h)
  have hbM : op b ∈ Ideal.span {op a'} := hM ▸ hNM (Ideal.mem_span_singleton_self (op b))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hbM
  have hbr : b = a' * r.unop := by simpa using congrArg unop hr.symm
  have hb : b = b * (c * r.unop) := by
    conv_lhs => rw [hbr, hab]
    rw [mul_assoc]
  exact hb0 (eq_zero_of_eq_mul' (not_isUnit_mul_right hc _) hb)

/-- Every nonzero element of a local left chain ring with right ACCP is a unit times a power of
a fixed element. -/
theorem exists_forall_eq_unit_mul_pow (hl : LC R) (hacc : P_88.right R) :
    ∃ p : R, ∀ a : R, a ≠ 0 → ∃ k : ℕ, ∃ w : R, IsUnit w ∧ a = w * p ^ k := by
  classical
  by_cases hirr : ∃ x : R, ¬IsUnit x ∧ ∀ b c : R, ¬IsUnit b → ¬IsUnit c → x ≠ b * c
  swap
  · -- every non-unit is a product of two non-units: `R` is a division ring
    push Not at hirr
    refine ⟨0, fun a ha => ⟨0, a, ?_, by simp⟩⟩
    by_contra hau
    refine ha (eq_zero_of_forall_eq_mul hacc (S := {a | ¬IsUnit a}) ?_ hau)
    intro y hy _
    obtain ⟨b, c, hb, hc, hbc⟩ := hirr y hy
    exact ⟨b, hb, c, hc, hbc⟩
  obtain ⟨x, hx, hxirr⟩ := hirr
  -- every non-unit lies in `R x`
  have hRx : ∀ a : R, ¬IsUnit a → ∃ r, a = r * x := by
    intro a ha
    rcases hl a x with h | ⟨r, hr⟩
    · exact h
    · by_cases hru : IsUnit r
      · obtain ⟨v, rfl⟩ := hru
        exact ⟨↑v⁻¹, by rw [hr, ← mul_assoc, Units.inv_mul, one_mul]⟩
      · exact absurd hr (hxirr r a hru ha)
  -- outside `P = ⋂ R xⁿ`, an element is a unit times a power of `x`
  have hout : ∀ a : R, (¬ ∀ n : ℕ, ∃ r, a = r * x ^ n) →
      ∃ k : ℕ, ∃ w : R, IsUnit w ∧ a = w * x ^ k := by
    intro a ha
    push Not at ha
    have hn0 : Nat.find ha ≠ 0 := by
      intro h0
      have := Nat.find_spec ha a
      rw [h0, pow_zero, mul_one] at this
      exact this rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hlt : m < Nat.find ha := by omega
    have := Nat.find_min ha hlt
    push Not at this
    obtain ⟨r, hr⟩ := this
    refine ⟨m, r, ?_, hr⟩
    by_contra hru
    obtain ⟨r', hr'⟩ := hRx r hru
    refine Nat.find_spec ha r' ?_
    rw [hm, hr, hr', pow_succ', mul_assoc]
  -- `P = 0`
  have hP : ∀ a : R, (∀ n : ℕ, ∃ r, a = r * x ^ n) → a = 0 := by
    intro a ha
    refine eq_zero_of_forall_eq_mul hacc (S := {a | ∀ n : ℕ, ∃ r, a = r * x ^ n}) ?_ ha
    intro p hp hp0
    obtain ⟨s, hs⟩ := hp 1
    rw [pow_one] at hs
    refine ⟨s, ?_, x, hx, hs⟩
    by_contra hsP
    obtain ⟨j, v, ⟨vu, rfl⟩, hsv⟩ := hout s hsP
    obtain ⟨w, hw⟩ := hp (j + 2)
    have e1 : p = vu * x ^ (j + 1) := by rw [hs, hsv, mul_assoc, ← pow_succ]
    have e2 : p = w * x * x ^ (j + 1) := by
      rw [hw, show j + 2 = (j + 1) + 1 from rfl, pow_succ', mul_assoc]
    have hxj : x ^ (j + 1) = (↑vu⁻¹ * (w * x)) * x ^ (j + 1) := by
      calc x ^ (j + 1) = ↑vu⁻¹ * (↑vu * x ^ (j + 1)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑vu⁻¹ * (w * x * x ^ (j + 1)) := by rw [← e1, e2]
        _ = (↑vu⁻¹ * (w * x)) * x ^ (j + 1) := by simp only [mul_assoc]
    have h0 := eq_zero_of_eq_mul (not_isUnit_mul_left (not_isUnit_mul_left hx w) _) hxj
    exact hp0 (by rw [e1, h0, mul_zero])
  exact ⟨x, fun a ha => hout a fun h => ha (hP a h)⟩

/-- Left chain ring ∧ right ACCP ⟹ left principal ideal ring. -/
theorem isPrincipalIdealRing (h76 : P_76.left R) (h88 : P_88.right R) :
    IsPrincipalIdealRing R := by
  obtain ⟨p, hp⟩ := exists_forall_eq_unit_mul_pow (lc_of_P76 h76) h88
  exact isPrincipalIdealRing_of_forall_eq_unit_mul_pow hp

end ChainACCP

variable {R : Type u} [Ring R]

/-- **T_100813** (DaRT side codes `2 ∧ 3 ⟹ 2`): *left uniserial ∧ right ACCP ⟹ left principal ideal
ring*. -/
@[dart_ring_theorem]
theorem T_100813 : P_76.left R ∧ P_88.right R → P_66.left R := by
  rintro ⟨h76, h88⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨fun I => ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩
  have : IsLocalRing R := ((T_71 (R := R)).mp h76 : P_23 R ∧ P_77.left R).1
  exact ChainACCP.isPrincipalIdealRing h76 h88

/-- The mirror of **T_100813**: *right uniserial ∧ left ACCP ⟹ right principal ideal ring*. -/
theorem T_100813_mirror : P_76.right R ∧ P_88.left R → P_66.right R := fun ⟨h76, h88⟩ =>
  T_100813 (R := Rᵐᵒᵖ) ⟨h76, RingProperty.right_op_of_left R h88⟩

end DartLean
