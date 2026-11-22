module

public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.Algebra.Group.Center

@[expose] public section

namespace DartLean

/-! # Ore from central multiples (elementwise)

If every regular `s` has a multiple `t * s` that is **central and regular**, then `R` is left
Ore: `(r t) s = (t s) r`.  Symmetrically, central regular `s * t` gives right Ore.  This is the
elementwise core of the central-localization lemma: e.g. a triangular
matrix `s` over a commutative domain has `s · adj(s) = det(s)`. -/

namespace OreCentralMultiple

open MulOpposite

variable {R : Type*} [Ring R]

theorem op_mem_nonZeroDivisors {x : R} (hx : x ∈ nonZeroDivisors R) :
    op x ∈ nonZeroDivisors Rᵐᵒᵖ := by
  obtain ⟨hL, hR⟩ := Submonoid.mem_inf.mp hx
  refine Submonoid.mem_inf.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have : y.unop * x = 0 := by simpa using congrArg unop hy
    exact unop_injective (by simpa using hR _ this)
  · have : x * y.unop = 0 := by simpa using congrArg unop hy
    exact unop_injective (by simpa using hL _ this)

theorem unop_mem_nonZeroDivisors {x : Rᵐᵒᵖ} (hx : x ∈ nonZeroDivisors Rᵐᵒᵖ) :
    x.unop ∈ nonZeroDivisors R := by
  obtain ⟨hL, hR⟩ := Submonoid.mem_inf.mp hx
  refine Submonoid.mem_inf.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have : op y * x = 0 := unop_injective (by simpa using hy)
    simpa using congrArg unop (hR _ this)
  · have : x * op y = 0 := unop_injective (by simpa using hy)
    simpa using congrArg unop (hL _ this)

/-- **Left Ore from central regular left multiples.** -/
theorem P_94_left (h : ∀ s ∈ nonZeroDivisors R, ∃ t : R,
    t * s ∈ nonZeroDivisors R ∧ t * s ∈ Set.center R) : P_94.left R := by
  choose t ht using h
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ r * t s s.property
    oreDenom := fun _ s ↦ ⟨t s s.property * s, (ht s s.property).1⟩
    ore_eq := fun r s ↦ by
      change t s s.property * s * r = r * t s s.property * s
      rw [mul_assoc r]
      exact ((Set.mem_center_iff.mp (ht s s.property).2).comm r).eq }⟩

/-- **Right Ore from central regular right multiples.** -/
theorem P_94_right (h : ∀ s ∈ nonZeroDivisors R, ∃ t : R,
    s * t ∈ nonZeroDivisors R ∧ s * t ∈ Set.center R) : P_94.right R := by
  refine P_94_left (R := Rᵐᵒᵖ) fun s hs => ?_
  obtain ⟨t, ht1, ht2⟩ := h s.unop (unop_mem_nonZeroDivisors hs)
  refine ⟨op t, ?_, ?_⟩
  · have := op_mem_nonZeroDivisors ht1
    simpa using this
  · rw [Set.mem_center_iff]
    have hc := (Set.mem_center_iff).mp ht2
    refine ⟨fun a => ?_, fun _ _ => (mul_assoc _ _ _).symm, fun _ _ => mul_assoc _ _ _⟩
    change op t * s * a = a * (op t * s)
    apply unop_injective
    simp only [unop_mul, unop_op]
    exact (hc.comm a.unop).eq.symm

end OreCentralMultiple

end DartLean
