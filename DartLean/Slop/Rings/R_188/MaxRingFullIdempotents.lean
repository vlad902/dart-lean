module

public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents

@[expose] public section

universe u

namespace DartLean

/-! # Orthogonal idempotents with a weak fullness hypothesis

`MaxRingIND.not_P_148_left_of_orthogonalIdempotents_of_full` asks each idempotent `e i` to satisfy
`a * e i * b = 1`.  Here the hypothesis is only that some finite product
`∏ⱼ (1 - aⱼ · e i · bⱼ)` vanishes.  This still forces `e i` to act nontrivially on every nonzero
module: if `e i` kills `M`, every factor acts as the identity on `M`, so `0` does too.  Typical
use: finitely many conjugates `aⱼ e bⱼ` of a commuting idempotent cover `1`
(`∏ (1 - fⱼ) = 0`), as for the idempotents of `C(Y, ℚ) ⋊ H` attached to clopen sets of a
minimal system `Y`. -/

namespace MaxRingIND

variable {R : Type u} [Ring R]

/-- If `∏ⱼ (1 - aⱼ e bⱼ) = 0`, then `e` acts nontrivially on every nontrivial module. -/
theorem exists_smul_ne_zero_of_list_prod {M : Type*} [AddCommGroup M] [Module R M]
    [Nontrivial M] {e : R} (l : List (R × R))
    (hl : (l.map fun p => 1 - p.1 * e * p.2).prod = 0) : ∃ m : M, e • m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ (l : List (R × R)) (m : M),
      (l.map fun p => 1 - p.1 * e * p.2).prod • m = m := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro m
      rw [List.map_cons, List.prod_cons, mul_smul, ih, sub_smul, one_smul, mul_smul, mul_smul,
        hcon, smul_zero, sub_zero]
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (by rw [← key l m, hl, zero_smul])

/-- The vanishing product condition passes to `Rᵐᵒᵖ`. -/
theorem list_prod_op {e : R} (l : List (R × R))
    (hl : (l.map fun p => 1 - p.1 * e * p.2).prod = 0) :
    (((l.map fun p => (MulOpposite.op p.2, MulOpposite.op p.1)).reverse).map
      fun p => 1 - p.1 * MulOpposite.op e * p.2).prod = 0 := by
  have h := congrArg MulOpposite.op hl
  rw [MulOpposite.op_list_prod, MulOpposite.op_zero, List.map_map] at h
  rw [List.map_reverse, List.map_map]
  convert h using 3
  refine List.map_congr_left fun p _ => ?_
  simp [mul_assoc]

/-- **List-fullness form.**  Orthogonal idempotents `(e i)` with `|R| < 2^|ι|`, each
satisfying `∏ⱼ (1 - aⱼ e i bⱼ) = 0` for some finite list, rule out the left max property. -/
theorem not_P_148_left_of_orthogonalIdempotents_of_listFull [Nontrivial R] {ι : Type u}
    {e : ι → R} (he : OrthogonalIdempotents e)
    (hfull : ∀ i, ∃ l : List (R × R), (l.map fun p => 1 - p.1 * e i * p.2).prod = 0)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.left R := by
  intro h
  obtain ⟨F, hF⟩ := exists_injective_set_of_P_148_left_of_act h _
    (iSupIndep_span_of_orthogonalIdempotents he) fun i => by
      obtain ⟨l, hl⟩ := hfull i
      exact ⟨e i, Submodule.mem_span_singleton_self _, fun M _ _ _ =>
        exists_smul_ne_zero_of_list_prod l hl⟩
  have := Cardinal.mk_le_of_injective hF
  rw [Cardinal.mk_set] at this
  exact absurd hlt (not_lt.mpr this)

/-- Right-handed mirror of `not_P_148_left_of_orthogonalIdempotents_of_listFull`. -/
theorem not_P_148_right_of_orthogonalIdempotents_of_listFull [Nontrivial R] {ι : Type u}
    {e : ι → R} (he : OrthogonalIdempotents e)
    (hfull : ∀ i, ∃ l : List (R × R), (l.map fun p => 1 - p.1 * e i * p.2).prod = 0)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.right R :=
  not_P_148_left_of_orthogonalIdempotents_of_listFull (R := Rᵐᵒᵖ) (orthogonalIdempotents_op he)
    (fun i => by
      obtain ⟨l, hl⟩ := hfull i
      exact ⟨_, list_prod_op l hl⟩)
    (by rwa [Cardinal.mk_congr MulOpposite.opEquiv.symm])

end MaxRingIND

end DartLean
