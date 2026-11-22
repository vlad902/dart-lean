module

public import DartLean.Slop.Rings.R_31.Ideals
public import DartLean.Slop.Rings.R_31.InfNeBot
public import DartLean.Slop.FreeAlgebra.FreeAlgebraSubsets
public import DartLean.Ring

@[expose] public section

namespace DartLean

universe u

/-! # The singular ideals of `RING_000031` (`SUB_5`, `SUB_6`)

Both one-sided singular ideals of Bergman's ring `R = KS/cKS` (Chatters–Hajarnavis, *Rings with
Chain Conditions*, Example 1.36) are the augmentation ideal `U = ker aug`.  `R` is uniform on both
sides, so the singular ideal is the set of one-sided zero divisors; it is a two-sided ideal
containing the nonzero square-zero element `basisElem t` and not `1`, and the only such ideal is
`U` (`twoSidedIdeal_trichotomy`).  (Kept out of `Subsets.lean`, which `Ideals.lean` imports.) -/

namespace R_31

variable {prm : Param.{u}}

/-- `u = basisElem t` (`t(x) = x + 1/2`) is a nonzero square-zero element of the augmentation
ideal. -/
theorem basisElem_t_mul_self (prm : Param.{u}) :
    basisElem prm (t prm) * basisElem prm (t prm) = 0 :=
  basisElem_mul_basisElem_eq_zero t_mul_t_ge

theorem aug_basisElem_t (prm : Param.{u}) : aug prm (basisElem prm (t prm)) = 0 :=
  aug_basisElem_of_ne fun h1 => by
    have := congrArg valP h1
    rw [valP_one] at this
    simp [valP, coe_t] at this

/-- A two-sided ideal of `R_31` that contains `basisElem t` but not `1` is `ker aug`. -/
theorem eq_ker_aug_of_mem {I : TwoSidedIdeal (R_31 prm)} (ht : basisElem prm (t prm) ∈ I)
    (h1 : (1 : R_31 prm) ∉ I) : I = TwoSidedIdeal.ker (aug prm : R_31 prm →+* prm.K) := by
  rcases twoSidedIdeal_trichotomy I with h | h | h
  · rw [h, TwoSidedIdeal.mem_bot] at ht
    exact absurd ht (basisElem_ne_zero_of_mem_T t_mem_T)
  · exact h
  · exact absurd (h ▸ TwoSidedIdeal.mem_top (x := (1 : R_31 prm))) h1

end R_31

open R_31 in
/-- **`SUB_6` (left singular ideal) for `RING_000031`**: the augmentation ideal
`U = span_K (T ∖ {1})`.  `R` is left uniform (`inf_ne_bot_left`), so `x` is singular iff
`l(x) ≠ 0`; the singular ideal is a proper two-sided ideal containing the square-zero
`basisElem t`, hence equals `U` by the ideal trichotomy `0 ⊂ U ⊂ R`. -/
theorem R_31_mem_singularIdeal_iff (prm : R_31.Param.{u}) (x : R_31 prm) :
    x ∈ singularIdeal (R_31 prm) ↔ aug prm x = 0 := by
  have hu := mem_singularIdeal_iff_of_uniform (R := R_31 prm) (inf_ne_bot_left prm)
  have heq : singularIdeal (R_31 prm) = TwoSidedIdeal.ker (aug prm : R_31 prm →+* prm.K) := by
    refine eq_ker_aug_of_mem ((hu _).mpr fun hbot => ?_) fun h1 => ?_
    · have hm : basisElem prm (t prm) ∈ leftAnnihilator {basisElem prm (t prm)} :=
        mem_leftAnnihilator_singleton.mpr (basisElem_t_mul_self prm)
      rw [hbot, Submodule.mem_bot] at hm
      exact basisElem_ne_zero_of_mem_T t_mem_T hm
    · apply (hu 1).mp h1
      refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
      simpa using mem_leftAnnihilator_singleton.mp hy
  rw [heq, TwoSidedIdeal.mem_ker]
  rfl

open R_31 in
/-- `singularIdeal (R_31 prm)` as a set (`R_31_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_31_singularIdeal_eq (prm : R_31.Param.{u}) :
    (singularIdeal (R_31 prm) : Set (R_31 prm)) = {x : R_31 prm | aug prm x = 0} :=
  Set.ext fun y => R_31_mem_singularIdeal_iff (x := y)

open R_31 in
/-- **`SUB_5` (right singular ideal) for `RING_000031`**: also the augmentation ideal, by the
mirror argument (`R` is right uniform, `inf_ne_bot_right`). -/
theorem R_31_mem_singularIdeal_op_iff (prm : R_31.Param.{u}) (x : (R_31 prm)ᵐᵒᵖ) :
    x ∈ singularIdeal (R_31 prm)ᵐᵒᵖ ↔ aug prm x.unop = 0 := by
  have hu := mem_singularIdeal_iff_of_uniform (R := (R_31 prm)ᵐᵒᵖ) (inf_ne_bot_right prm)
  have heq : (singularIdeal (R_31 prm)ᵐᵒᵖ).unop =
      TwoSidedIdeal.ker (aug prm : R_31 prm →+* prm.K) := by
    refine eq_ker_aug_of_mem (TwoSidedIdeal.mem_unop_iff.mpr ((hu _).mpr fun hbot => ?_))
      fun h1 => ?_
    · have hm : MulOpposite.op (basisElem prm (t prm)) ∈
          leftAnnihilator {MulOpposite.op (basisElem prm (t prm))} :=
        mem_leftAnnihilator_singleton.mpr (by
          rw [← MulOpposite.op_mul, basisElem_t_mul_self, MulOpposite.op_zero])
      rw [hbot, Submodule.mem_bot] at hm
      exact basisElem_ne_zero_of_mem_T t_mem_T (MulOpposite.op_injective hm)
    · apply (hu _).mp (TwoSidedIdeal.mem_unop_iff.mp h1)
      refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
      simpa using mem_leftAnnihilator_singleton.mp hy
  rw [← MulOpposite.op_unop x, ← TwoSidedIdeal.mem_unop_iff, heq, TwoSidedIdeal.mem_ker]
  rfl

open R_31 in
/-- `singularIdeal (R_31 prm)ᵐᵒᵖ` as a set (`R_31_mem_singularIdeal_op_iff`). -/
@[dart_ring_fact]
theorem R_31_singularIdeal_op_eq (prm : R_31.Param.{u}) :
    (singularIdeal (R_31 prm)ᵐᵒᵖ : Set ((R_31 prm)ᵐᵒᵖ)) =
      {x : (R_31 prm)ᵐᵒᵖ | aug prm x.unop = 0} :=
  Set.ext fun y => R_31_mem_singularIdeal_op_iff (x := y)

open R_31 in
/-- **`SUB_9` (zero divisors) for `RING_000031`**: the augmentation ideal `U = ker aug`.  An
element of `U` lies in the left singular ideal, so (by left uniformity) it has a nonzero left
annihilator; an element outside `U` lies in neither singular ideal, so (by uniformity on both
sides) both of its one-sided annihilators vanish. -/
theorem R_31_mem_zeroDivisors_iff (prm : R_31.Param.{u}) (x : R_31 prm) :
    x ∈ zeroDivisors (R_31 prm) ↔ aug prm x = 0 := by
  have hl := mem_singularIdeal_iff_of_uniform (R := R_31 prm) (inf_ne_bot_left prm)
  have hr := mem_singularIdeal_iff_of_uniform (R := (R_31 prm)ᵐᵒᵖ) (inf_ne_bot_right prm)
  simp only [zeroDivisors, Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_contra hax
    apply hx
    rw [mem_nonZeroDivisors_iff]
    constructor
    · intro y hy
      have hbot : leftAnnihilator {MulOpposite.op x} = ⊥ := by
        by_contra hne
        exact hax ((R_31_mem_singularIdeal_op_iff prm (MulOpposite.op x)).mp ((hr _).mpr hne))
      have : MulOpposite.op y ∈ leftAnnihilator {MulOpposite.op x} :=
        mem_leftAnnihilator_singleton.mpr (by rw [← MulOpposite.op_mul, hy, MulOpposite.op_zero])
      rw [hbot] at this
      exact MulOpposite.op_injective ((Submodule.mem_bot _).mp this)
    · intro y hy
      have hbot : leftAnnihilator {x} = ⊥ := by
        by_contra hne
        exact hax ((R_31_mem_singularIdeal_iff prm x).mp ((hl x).mpr hne))
      have : y ∈ leftAnnihilator {x} := mem_leftAnnihilator_singleton.mpr hy
      rw [hbot] at this
      exact (Submodule.mem_bot _).mp this
  · intro hax hx
    have hne := (hl x).mp ((R_31_mem_singularIdeal_iff prm x).mpr hax)
    apply hne
    refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
    exact (mem_nonZeroDivisors_iff.mp hx).2 y (mem_leftAnnihilator_singleton.mp hy)

open R_31 in
/-- `zeroDivisors (R_31 prm)` as a set (`R_31_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_31_zeroDivisors_eq (prm : R_31.Param.{u}) :
    (zeroDivisors (R_31 prm) : Set (R_31 prm)) = {x : R_31 prm | aug prm x = 0} :=
  Set.ext fun y => R_31_mem_zeroDivisors_iff (x := y)

end DartLean
