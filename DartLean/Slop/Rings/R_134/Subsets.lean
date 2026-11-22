module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_134.P_21
public import DartLean.Slop.Rings.R_134.P_107
public import DartLean.Slop.FreeAlgebra.FreeAlgebraSubsets

import DartLean.Slop.Rings.R_134.GlobalDim
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

namespace DartLean

/-! # DART's recorded subsets for `RING_000134`

Both are read off the normal form `R_134 = 𝔽₂[c] ⊕ 𝔽₂a ⊕ 𝔽₂b`
(`DartLean/Slop/Rings/R_134/NormalForm.lean`), whose square-zero part is `N` and whose quotient
`R_134 ↠ 𝔽₂[c]` is `toPoly`.

* `R_134_idempotents_eq` (DART `SUBSET_000004`, also `PROP_000037`): an idempotent maps to an
  idempotent of the domain `𝔽₂[X]`, hence to `0` or `1`; in either case the difference from `0`
  resp. `1` is an idempotent lying in the square-zero ideal `N`, hence `0`.
* `R_134_jacobson_eq` (DART `SUBSET_000001`, recorded there as `(a) = (a,b)`): `N` is a
  square-zero two-sided ideal, so `1 + yn` is a unit for every `y` and `N ⊆ J(R)`; conversely
  `𝔽₂[X]` is semiprimitive (Amitsur), so `J(R) ⊆ ker toPoly = N`.  Note `b = ca ∈ (a)` and
  `a = cb ∈ (b)`, which is DART's own remark that the two ideals coincide. -/

/-- **DART's recorded idempotent set for `RING_000134`**: `{0, 1}`. -/
@[dart_ring_fact]
theorem R_134_idempotents_eq : idempotents R_134 = {0, 1} := by
  ext e
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  change IsIdempotentElem e ↔ _
  constructor
  · intro he
    have hp : IsIdempotentElem (R_134.toPoly e) := by
      unfold IsIdempotentElem; rw [← map_mul, he]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hp with h0 | h1
    · refine Or.inl ?_
      have hN : e ∈ R_134.N := R_134.mem_N_of_toPoly_eq_zero h0
      rw [← he]
      exact R_134.N_mul_N hN hN
    · refine Or.inr ?_
      have hN : 1 - e ∈ R_134.N := by
        refine R_134.mem_N_of_toPoly_eq_zero ?_
        rw [map_sub, map_one, h1, sub_self]
      have hidem : (1 - e) * (1 - e) = 1 - e := by
        have : (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
        rw [this, he]; abel
      have : (1 : R_134) - e = 0 := by rw [← hidem]; exact R_134.N_mul_N hN hN
      linear_combination (norm := abel) -this
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- **DART's recorded Jacobson radical for `RING_000134`**: `J(R) = (a) = (a, b) = N`. -/
@[dart_ring_fact]
theorem R_134_jacobson_eq :
    Ring.jacobson R_134 = Ideal.span {R_134.a, R_134.b} := by
  rw [← R_134.Nideal_eq_span]
  refine le_antisymm (fun z hz => ?_) (fun n hn => ?_)
  · exact R_134.mem_N_of_toPoly_eq_zero (R_134_toPoly_eq_zero_of_mem_jacobson hz)
  · rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    exact R_134.isUnit_of_mem_N (R_134.Nideal.smul_mem y hn)

/-- The units of `R_134` are the elements with image `1` in `F₂[c]` (killing `a, b`): the kernel of
`R_134 ↠ F₂[X]` is `J = (a, b)`, and `F₂[X]ˣ = {1}`. -/
theorem R_134_mem_units_iff (z : R_134) : z ∈ units R_134 ↔ R_134.toPoly z = 1 := by
  change IsUnit z ↔ _
  rw [isUnit_iff_isUnit_map_of_ker_le_jacobson R_134.toPoly
    (fun p => ⟨R_134.evalc p, R_134.toPoly_evalc p⟩) (fun x hx => by
      rw [R_134_jacobson_eq, ← R_134.Nideal_eq_span]
      exact R_134.mem_N_of_toPoly_eq_zero hx), Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    have key : ∀ a : ZMod 2, IsUnit a → a = 1 := by decide
    rw [← h, key r hr, map_one]
  · intro h
    exact ⟨1, isUnit_one, by rw [h, map_one]⟩

/-- `units R_134` as a set (`R_134_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_134_units_eq :
    (units R_134 : Set R_134) = {z : R_134 | R_134.toPoly z = 1} :=
  Set.ext fun y => R_134_mem_units_iff (z := y)

namespace R_134

open Polynomial MulOpposite

/-- `c` acts on `N` by the swap `a ↔ b`, an involution. -/
theorem c_mul_c_mul_of_mem_N {m : R_134} (hm : m ∈ N) : c * (c * m) = m := by
  have h := N_subset hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp only [c_mul_a, c_mul_b]
  · simp only [c_mul_a, c_mul_b]
  · simp only [mul_add, c_mul_a, c_mul_b]

/-- `(c + 1)²` kills `N` from the left (characteristic `2`, `c² = 1` on `N`). -/
theorem c_add_one_sq_mul_of_mem_N {m : R_134} (hm : m ∈ N) : (c + 1) * ((c + 1) * m) = 0 := by
  have h2 : c * m + c * m = 0 := add_self _
  calc (c + 1) * ((c + 1) * m) = c * (c * m) + (c * m + c * m) + m := by noncomm_ring
    _ = 0 := by rw [c_mul_c_mul_of_mem_N hm, h2, add_zero, add_self]

theorem toPoly_c_add_one_sq_mul (y : R_134) :
    toPoly ((c + 1) * ((c + 1) * y)) = (X + 1) * ((X + 1) * toPoly y) := by
  rw [map_mul, map_mul, toPoly_c_add_one]

theorem c_add_one_sq_mul_ne_zero {y : R_134} (hy : toPoly y ≠ 0) :
    (c + 1) * ((c + 1) * y) ≠ 0 := fun h0 => by
  have := toPoly_c_add_one_sq_mul y
  rw [h0, map_zero] at this
  exact mul_ne_zero X_add_one_ne_zero (mul_ne_zero X_add_one_ne_zero hy) this.symm

end R_134

open R_134 Polynomial MulOpposite in
/-- **`SUB_9` for `RING_000134`**: `x = p(c) + n` is a zero divisor iff `p(0) = 0` or `p(1) = 0`.
If `p(0) = 0` then `a x = p(0) a = 0`; if `p(1) = 0` then `x z = p(1) z = 0` (`z = a + b`).
Otherwise `p ≠ 0` and `p(c)` acts invertibly on `N` (on `𝔽₂ z` by `p(1)`, on `N/𝔽₂ z` by `p(1)`),
so `x y = 0` or `y x = 0` forces first `toPoly y = 0` and then `y = 0`. -/
theorem R_134_mem_zeroDivisors_iff (x : R_134) :
    x ∈ zeroDivisors R_134 ↔ χ₀ x = 0 ∨ χ₁ x = 0 := by
  change x ∉ nonZeroDivisors R_134 ↔ _
  constructor
  · intro hx
    by_contra h
    push Not at h
    obtain ⟨h0, h1⟩ := h
    have h0' : χ₀ x = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases _).resolve_left h0
    have h1' : χ₁ x = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases _).resolve_left h1
    have hp : toPoly x ≠ 0 := fun hp => h0 (by rw [χ₀_apply, hp, coeff_zero])
    apply hx
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have hyN : y ∈ N := mem_N_of_toPoly_eq_zero (by
        have := congrArg toPoly hy
        rw [map_mul, map_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hp)
      have hA := coA_mul_of_mem_N x hyN
      have hB := coB_mul_of_mem_N x hyN
      rw [hy, map_zero] at hA hB
      have hs := ea_add_eb x
      rw [h1'] at hs
      have key : ∀ e f u v : ZMod 2, e + f = 1 → 0 = e * u + f * v → 0 = f * u + e * v →
          u = 0 ∧ v = 0 := by decide
      obtain ⟨hu, hv⟩ := key _ _ _ _ hs hA hB
      exact eq_zero_of_mem_N hyN hu hv
    · have hyN : y ∈ N := mem_N_of_toPoly_eq_zero (by
        have := congrArg toPoly hy
        rw [map_mul, map_zero] at this
        exact (mul_eq_zero.mp this).resolve_right hp)
      rw [N_mul' hyN, h0', map_one, one_mul] at hy
      exact hy
  · rintro (h | h) hx
    · have := hx.2 a (by rw [N_mul' a_mem_N, h, map_zero, zero_mul])
      exact a_ne_zero this
    · have := hx.1 z (by rw [mul_z, h, map_zero, zero_mul])
      exact z_ne_zero this

open R_134 Polynomial MulOpposite in
/-- `zeroDivisors R_134` as a set (`R_134_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_134_zeroDivisors_eq :
    (zeroDivisors R_134 : Set R_134) = {x : R_134 | χ₀ x = 0 ∨ χ₁ x = 0} :=
  Set.ext fun y => R_134_mem_zeroDivisors_iff (x := y)

open R_134 Polynomial MulOpposite in
/-- **`SUB_7` for `RING_000134`**: the right socle is `N = {0, a, b, a + b}`: each `0 ≠ n ∈ N`
spans the minimal right ideal `{0, n}`, while `x ∉ N` has `x ∉ x c R` by degree. -/
theorem R_134_mem_socle_op_iff (x : R_134ᵐᵒᵖ) :
    x ∈ Ring.socle R_134ᵐᵒᵖ ↔ toPoly x.unop = 0 := by
  constructor
  · intro hx
    have hle := socle_le_of_forall_notMem_span (R := R_134ᵐᵒᵖ) Nop fun W hW => by
      have hp : toPoly W.unop ≠ 0 := fun hp => hW (mem_N_of_toPoly_eq_zero hp)
      refine ⟨op c, fun h => ?_, fun h => ?_⟩
      · have := congrArg (fun Y => toPoly Y.unop) h
        simp only [unop_mul, unop_op, unop_zero, map_mul, toPoly_c, map_zero] at this
        exact mul_ne_zero hp X_ne_zero this
      · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h
        have := congrArg (fun Y => toPoly Y.unop) hs
        simp only [unop_mul, unop_op, map_mul, toPoly_c] at this
        have h1 : toPoly W.unop * (X * toPoly s.unop) = toPoly W.unop * 1 := by
          rw [mul_one, ← mul_assoc]; exact this
        have hu := mul_left_cancel₀ hp h1
        exact not_isUnit_X (IsUnit.of_mul_eq_one _ hu)
    exact toPoly_eq_zero_of_mem_N (hle hx)
  · intro hx
    have hN : x.unop ∈ N := mem_N_of_toPoly_eq_zero hx
    by_cases h0 : x.unop = 0
    · rw [← op_unop x, h0, op_zero]; exact zero_mem _
    · have hA := isAtom_span_op hN h0
      have := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hA)
      exact this (by rw [op_unop]; exact Ideal.mem_span_singleton_self _)

open R_134 Polynomial MulOpposite in
/-- `Ring.socle R_134ᵐᵒᵖ` as a set (`R_134_mem_socle_op_iff`). -/
@[dart_ring_fact]
theorem R_134_socle_op_eq :
    (Ring.socle R_134ᵐᵒᵖ : Set R_134ᵐᵒᵖ) = {x : R_134ᵐᵒᵖ | toPoly x.unop = 0} :=
  Set.ext fun y => R_134_mem_socle_op_iff (x := y)

open R_134 Polynomial in
/-- **`SUB_6` (left singular ideal) for `RING_000134`**: `N = ker toPoly`.  For `n ∈ N` and
`y ≠ 0`, either `y ∈ N` (and `y n = 0`) or `(c + 1)² y ≠ 0` kills `n` (`(c + 1)²N = 0`); and an
element with `toPoly x ≠ 0` is killed by no nonzero `r c`. -/
theorem R_134_mem_singularIdeal_iff (x : R_134) :
    x ∈ singularIdeal R_134 ↔ toPoly x = 0 := by
  rw [mem_singularIdeal_iff_forall]
  constructor
  · intro h
    have hc0 : c ≠ 0 := fun h0 => X_ne_zero (by rw [← toPoly_c, h0, map_zero])
    obtain ⟨r, hr, hrx⟩ := h c hc0
    have hrc : toPoly (r * c) ≠ 0 := by
      intro h0
      rw [map_mul, toPoly_c] at h0
      have hr0 : toPoly r = 0 := (mul_eq_zero.mp h0).resolve_right X_ne_zero
      apply hr
      rw [N_mul' (mem_N_of_toPoly_eq_zero hr0), χ₀_c, map_zero, zero_mul]
    have := congrArg toPoly hrx
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hrc
  · intro hx y hy
    have hxN := mem_N_of_toPoly_eq_zero hx
    by_cases hyN : toPoly y = 0
    · exact ⟨1, by rwa [one_mul], by rw [one_mul, N_mul_N (mem_N_of_toPoly_eq_zero hyN) hxN]⟩
    · refine ⟨(c + 1) * (c + 1), by rw [mul_assoc]; exact c_add_one_sq_mul_ne_zero hyN, ?_⟩
      have : (c + 1) * (c + 1) * y * x = (c + 1) * ((c + 1) * (y * x)) := by
        simp only [mul_assoc]
      rw [this]
      exact c_add_one_sq_mul_of_mem_N (mul_mem_N y hxN)

open R_134 Polynomial in
/-- `singularIdeal R_134` as a set (`R_134_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_134_singularIdeal_eq :
    (singularIdeal R_134 : Set R_134) = {x : R_134 | toPoly x = 0} :=
  Set.ext fun y => R_134_mem_singularIdeal_iff (x := y)

open R_134 Polynomial MulOpposite in
/-- **`SUB_5` (right singular ideal) for `RING_000134`**: also `N`.  For `n ∈ N` and `y ≠ 0`,
either `y ∈ N` (and `n y = 0`) or `y c ≠ 0` and `n y c = χ₀(c) n y = 0`; conversely
`y = (c + 1)²` has no nonzero right multiple in `N`. -/
theorem R_134_mem_singularIdeal_op_iff (x : R_134ᵐᵒᵖ) :
    x ∈ singularIdeal R_134ᵐᵒᵖ ↔ toPoly x.unop = 0 := by
  rw [← op_unop x, DartLean.op_mem_singularIdeal_iff_forall, unop_op]
  constructor
  · intro h
    have hy : (c + 1) * (c + 1) ≠ (0 : R_134) := by
      have := c_add_one_sq_mul_ne_zero (y := 1) (by simp)
      rwa [mul_one] at this
    obtain ⟨r, hr, hxr⟩ := h _ hy
    have hyr : toPoly ((c + 1) * (c + 1) * r) ≠ 0 := by
      intro h0
      rw [mul_assoc] at h0 hr
      rw [toPoly_c_add_one_sq_mul] at h0
      have hr0 : toPoly r = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left X_add_one_ne_zero)).resolve_left
          X_add_one_ne_zero
      exact hr (c_add_one_sq_mul_of_mem_N (mem_N_of_toPoly_eq_zero hr0))
    have := congrArg toPoly hxr
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hyr
  · intro hx y hy
    have hxN := mem_N_of_toPoly_eq_zero hx
    by_cases hyN : toPoly y = 0
    · exact ⟨1, by rwa [mul_one], by rw [mul_one, N_mul_N hxN (mem_N_of_toPoly_eq_zero hyN)]⟩
    · refine ⟨c, fun h0 => ?_, ?_⟩
      · have := congrArg toPoly h0
        rw [map_mul, toPoly_c, map_zero] at this
        exact mul_ne_zero hyN X_ne_zero this
      · rw [← mul_assoc, N_mul' (mem_N_mul hxN y), χ₀_c, map_zero, zero_mul]

open R_134 Polynomial MulOpposite in
/-- `singularIdeal R_134ᵐᵒᵖ` as a set (`R_134_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_134_singularIdeal_op_eq :
    (singularIdeal R_134ᵐᵒᵖ : Set R_134ᵐᵒᵖ) = {x : R_134ᵐᵒᵖ | toPoly x.unop = 0} :=
  Set.ext fun y => R_134_mem_singularIdeal_op_iff (x := y)

end DartLean
