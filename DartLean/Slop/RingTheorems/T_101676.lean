module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_157.Def

@[expose] public section

namespace DartLean

/-! # Stable range one from principal injectivity, UGP, coherence and Bézout

Coherence and Bézout make each element annihilator principal. A stable-range relation
then gives equality of two principal ideals, and UGP gives the requisite unit up to
an element of the double annihilator. Khurana and Lam's papers on internal
cancellation and stable-range-one elements do not state this implication. -/

private theorem stableRangeOne_of_principalAnnihilators {R : Type*} [Ring R]
    (hp : P_95.left R) (hu : P_157.right R)
    (hann : ∀ b : R, (LinearMap.ker (LinearMap.mulRight R b)).IsPrincipal) :
    P_27 Rᵐᵒᵖ := by
  intro a' b' x' h'
  let a := a'.unop
  let b := b'.unop
  let x := x'.unop
  have h : a * x + b = 1 := congrArg MulOpposite.unop h'
  obtain ⟨c, hc⟩ := hann b
  have hcb : c * b = 0 := by
    change c ∈ LinearMap.ker (LinearMap.mulRight R b)
    rw [hc]
    exact Ideal.subset_span rfl
  have hca : (c * a) * x = c := by
    have hh := congrArg (c * ·) h
    simpa [mul_add, ← mul_assoc, hcb] using hh
  have heq : {z : Rᵐᵒᵖ | ∃ t : Rᵐᵒᵖ, z = t * MulOpposite.op (c * a)} =
      {z : Rᵐᵒᵖ | ∃ t : Rᵐᵒᵖ, z = t * MulOpposite.op c} := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * MulOpposite.op a, by simp [← mul_assoc]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t * MulOpposite.op x, by rw [mul_assoc, ← MulOpposite.op_mul, hca]⟩
  obtain ⟨u, hunit, hcu⟩ := hu _ _ heq
  have hcu' : c * a = c * u.unop := congrArg MulOpposite.unop hcu
  obtain ⟨y, hy⟩ := (P_95_iff R).mp hp b (u.unop - a) (fun d hd => by
    have hmem : d ∈ LinearMap.ker (LinearMap.mulRight R b) := hd
    rw [hc] at hmem
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    simp [smul_eq_mul, mul_sub, mul_assoc, hcu'])
  refine ⟨MulOpposite.op y, ?_⟩
  have he : a + b * y = u.unop := by rw [← hy]; simp
  change IsUnit (MulOpposite.op (a + b * y))
  rw [he]
  exact hunit

private theorem stableRangeOne_of_coherent_bezout {R : Type*} [Ring R]
    (hp : P_95.left R) (hu : P_157.right R) (hc : P_87.left R) (hb : P_67.left R) :
    P_27 Rᵐᵒᵖ := by
  let : IsBezout R := hb
  apply stableRangeOne_of_principalAnnihilators hp hu
  intro b
  let f := LinearMap.mulRight R b
  let : Module.FinitePresentation R (LinearMap.range f) := hc _ (by
    rw [range_mulRight]
    exact Submodule.fg_span_singleton b)
  have hfg := Module.FinitePresentation.fg_ker f.rangeRestrict (fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩)
  rw [LinearMap.ker_rangeRestrict] at hfg
  exact IsBezout.isPrincipal_of_FG _ hfg

/-- Right principal injectivity, left UGP, right coherence and right Bézout give stable range one. -/
@[dart_ring_theorem]
theorem T_101676 {R : Type*} [Ring R] :
    P_95.right R ∧ P_157.left R ∧ P_87.right R ∧ P_67.right R → P_27 R := by
  rintro ⟨hp, hu, hc, hb⟩
  exact P_27.well_defined (RingEquiv.opOp R).symm
    (stableRangeOne_of_coherent_bezout hp ((RingProperty.left_iff_right_op R).mp hu) hc hb)

theorem T_101676_mirror {R : Type*} [Ring R] :
    P_95.left R ∧ P_157.right R ∧ P_87.left R ∧ P_67.left R → P_27 R :=
  fun ⟨hp, hu, hc, hb⟩ => P_27.well_defined (RingEquiv.opOp R).symm
    (P_27.symmetric (stableRangeOne_of_coherent_bezout hp hu hc hb))

end DartLean
