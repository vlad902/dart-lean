module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_59.Def
public import DartLean.Slop.MonoidAlgebra.MonoidAlgebraDegreeIdeal
public import DartLean.RingProperties.P_69.Def
public import DartLean.Slop.Rings.R_59.Letters
public import DartLean.RingProperties.P_10.Def

@[expose] public section

/-! # `R_59`: ring-property facts

Proofs of `P_m` facts about `R_59` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open OreLocalization MulOpposite

/-! ### `RING_000059` (Malcev's domain) is not an Ore domain, on either side

DART records `has_on_left = has_on_right = false`, citing Malcev's theorem that the ring is not a
subring of a division ring (A. I. Malcev, *On the immersion of an algebraic ring into a field*,
Math. Ann. **113** (1937) 686–691).

**We do not need Malcev's theorem.**  The Ore condition itself fails outright, and by a finite
computation: the defining relations `ax = by`, `cx = dy`, `au = bv` are all between words of
length `2`, and

* no relation word *ends* in `a` or `b`, so a word ending in `a` is never equal to a word ending
  in `b`, whence `R a ∩ R b = 0` (`eq_zero_of_mul_gen_eq`, `Letters.lean`);
* no relation word *starts* with `x` or `y`, so `x R ∩ y R = 0`
  (`eq_zero_of_gen_mul_eq`).

Mathlib's `OreSet S` supplies `oreDenom r s * r = oreNum r s * s` with `oreDenom r s` a
non-zero-divisor; taking `(r, s) = (a, b)` on the left and `(x, y)` on the right, that element is
forced to be `0`.

Note this refutation is **independent of `R_59_isDomain`**: `P_69` has `IsDomain`
as a *conjunct*, so the domain structure comes from the hypothesis being refuted. -/

/-- `PROP_000069` on the left: `RING_000059` is not a left Ore domain. -/
@[dart_ring_property]
theorem not_P_69_left_R_59 : ¬ P_69.left R_59 := by
  rintro ⟨hdom, ⟨hore⟩⟩
  have : IsDomain R_59 := hdom
  have : NoZeroDivisors R_59 := IsDomain.to_noZeroDivisors R_59
  have hbne : gen59 1 ≠ 0 := gen59_ne_zero 1
  have hbmem : gen59 1 ∈ nonZeroDivisors R_59 := mem_nonZeroDivisors_iff_ne_zero.mpr hbne
  set s : nonZeroDivisors R_59 := ⟨gen59 1, hbmem⟩ with hs
  have heq : (oreDenom (gen59 0) s : R_59) * gen59 0 = oreNum (gen59 0) s * (s : R_59) :=
    ore_eq (gen59 0) s
  have hz : (oreDenom (gen59 0) s : R_59) * gen59 0 = 0 :=
    eq_zero_of_mul_gen_eq 0 1 (by decide) _ _ heq
  rcases mul_eq_zero.mp hz with h | h
  · exact (mem_nonZeroDivisors_iff_ne_zero.mp (oreDenom (gen59 0) s).property) h
  · exact gen59_ne_zero 0 h

/-- `PROP_000069` on the right: `RING_000059` is not a right Ore domain.  `P_69.right R` is
`P_69.left Rᵐᵒᵖ`, so the same argument runs with the *first*-letter invariant. -/
@[dart_ring_property]
theorem not_P_69_right_R_59 : ¬ P_69.right R_59 := by
  rintro ⟨hdom, ⟨hore⟩⟩
  -- use the *hypothesis*'s domain structure, not the global `R_59_isDomain`
  have : IsDomain R_59ᵐᵒᵖ := hdom
  have : NoZeroDivisors R_59ᵐᵒᵖ := IsDomain.to_noZeroDivisors R_59ᵐᵒᵖ
  have hymem : (op (gen59 5) : R_59ᵐᵒᵖ) ∈ nonZeroDivisors R_59ᵐᵒᵖ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h => gen59_ne_zero 5 (op_injective h)
  set s : nonZeroDivisors R_59ᵐᵒᵖ := ⟨op (gen59 5), hymem⟩ with hs
  set r : R_59ᵐᵒᵖ := op (gen59 4) with hr
  set f : R_59 := (oreDenom r s : R_59ᵐᵒᵖ).unop with hf
  set g : R_59 := (oreNum r s : R_59ᵐᵒᵖ).unop with hg
  have heq : (oreDenom r s : R_59ᵐᵒᵖ) * r = oreNum r s * (s : R_59ᵐᵒᵖ) := ore_eq r s
  have key : gen59 4 * f = gen59 5 * g := by
    have h1 := congrArg MulOpposite.unop heq
    rw [hr, hs] at h1
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at h1
    exact h1
  have hz : gen59 4 * f = 0 := eq_zero_of_gen_mul_eq 4 5 (by decide) _ _ key
  have hz2 : (oreDenom r s : R_59ᵐᵒᵖ) * r = 0 := by
    apply MulOpposite.unop_injective
    rw [hr, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
    exact hz
  rcases mul_eq_zero.mp hz2 with h | h
  · exact (mem_nonZeroDivisors_iff_ne_zero.mp (oreDenom r s).property) h
  · rw [hr] at h
    exact gen59_ne_zero 4 (op_injective h)

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000059`: the free monoid on
eight letters is countable, hence so is its quotient `M_59`, hence so is `ℚ[M_59]`. -/
@[dart_ring_property]
theorem P_149_R_59 : P_149 R_59 := R_59_countable

end

section

/-- **`RING_000059` is not subdirectly irreducible** (`PROP_000178`): Malcev's relations are
length-homogeneous, so the ideals `R_{≥n}` spanned by the words of length `≥ n` are nonzero and
meet in `0`. -/
@[dart_ring_property]
theorem not_P_178_R_59 : ¬ P_178 R_59 :=
  MonoidAlgebraDegreeIdeal.not_P_178_of_degree (k := ℚ) (G := M_59) (fun m => (nf59 m).length)
    (fun m n => by rw [nf59_mul, R_59.length_mulN])
    (fun n => ⟨PresentedMonoid.mk Rel59 (FreeMonoid.ofList (List.replicate n 0)), by
      simp [nf59_mk, R_59.nf, R_59.length_mulN]⟩)

end

/-- **`PROP_000010` (reduced) for `RING_000059`**. -/
@[dart_ring_property]
theorem P_10_R_59 : P_10 R_59 :=
  (inferInstance : IsReduced R_59)

end DartLean
