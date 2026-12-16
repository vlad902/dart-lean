module

public import DartLean.Slop.Rings.R_224.Properties
public import DartLean.Slop.Rings.R_224.Trace
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

/-! # The Ore condition for the Herbera–Menal restricted product -/

namespace DartLean

open R_224

namespace R_224

/-- A sequence is regular exactly when all its coordinates are nonzero. -/
theorem mem_nonZeroDivisors_iff_eval_ne_zero (s : R_224) :
    s ∈ nonZeroDivisors R_224 ↔ ∀ i, eval i s ≠ 0 := by
  refine ⟨fun hs i hi => ?_, fun hs => mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩⟩
  · have hprod : s * single i 1 = 0 := by
      apply ext
      intro j
      rw [map_mul, eval_single, map_zero]
      by_cases h : j = i
      · subst j
        simp [hi]
      · simp [h]
    have hzero := (mem_nonZeroDivisors_iff.mp hs).1 _ hprod
    exact one_ne_zero (α := R_125.Frac) (by simpa using congrArg (eval i) hzero)
  · intro x h
    apply ext
    intro i
    have hi := congrArg (eval i) h
    simpa [map_mul, hs i] using hi
  · intro x h
    apply ext
    intro i
    have hi := congrArg (eval i) h
    simpa [map_mul, hs i] using hi

/-- Clear a left denominator of the fraction `rᵢsᵢ⁻¹` at each coordinate. Both
resulting sequences can be chosen entirely in the coefficient ring. -/
theorem exists_left_ore (r : R_224) (s : nonZeroDivisors R_224) :
    ∃ (a : R_224) (d : nonZeroDivisors R_224), (d : R_224) * r = a * (s : R_224) := by
  classical
  choose d hd ha using fun i : ℕ =>
    exists_left_denominator (fun _ : Unit => eval i r * (eval i (s : R_224))⁻¹)
  let d' : R_224 := RestrictedProduct.mk (fun i => (d i : R_125.Frac))
    (.of_forall fun i => (d i).property)
  let a' : R_224 := RestrictedProduct.mk
    (fun i => (d i : R_125.Frac) * (eval i r * (eval i (s : R_224))⁻¹))
    (.of_forall fun i => ha i ())
  have hd' : d' ∈ nonZeroDivisors R_224 := (mem_nonZeroDivisors_iff_eval_ne_zero d').mpr
    fun i hi => hd i (Subtype.ext hi)
  refine ⟨a', ⟨d', hd'⟩, ext fun i => ?_⟩
  rw [map_mul, map_mul]
  change (d i : R_125.Frac) * eval i r =
    ((d i : R_125.Frac) * (eval i r * (eval i (s : R_224))⁻¹)) * eval i (s : R_224)
  rw [mul_assoc, mul_assoc,
    inv_mul_cancel₀ ((mem_nonZeroDivisors_iff_eval_ne_zero (s : R_224)).mp s.property i), mul_one]

end R_224

/-- The restricted product is right Ore by the coordinatewise calculation on the
left and the involution. -/
@[dart_ring_property]
theorem P_94_right_R_224 : P_94.right R_224 := by
  apply P_94.well_defined opEquiv
  classical
  choose a d h using exists_left_ore
  refine ⟨⟨?_, a, d, h⟩⟩
  intro r t s he
  refine ⟨1, ?_⟩
  rw [Submonoid.coe_one, one_mul, one_mul]
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff.mp s.property).2
  rw [sub_mul, he, sub_self]

end DartLean
