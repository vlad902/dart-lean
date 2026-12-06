module

public import DartLean.Slop.Rings.R_223.P_72
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

/-! # `R_223` is neither left nor right coherent

In a left coherent ring the left annihilator of an element `b` is finitely generated (Chase): the
principal left ideal `R b` is finitely presented, and `l(b)` is the kernel of the surjection
`R ↠ R b`, `r ↦ r b` (`R_223.P87.fg_ker_mulRight_of_coherent`, for an arbitrary ring).  For
`A = ∑ₖ Xᵏ E_{2k,2k} ∈ R_223` neither `l(A)` nor `r(A)` is finitely generated
(`R_223.P72.not_fg_ker_left`, `R_223.P72.not_fg_ker_right`). -/

namespace DartLean

open R_222

namespace R_223.P87

/-- **Chase**: over a ring in which every finitely generated left ideal is finitely presented,
the left annihilator `ker (r ↦ r * b)` of any element `b` is finitely generated. -/
theorem fg_ker_mulRight_of_coherent {R : Type*} [Ring R]
    (h : ∀ I : Ideal R, I.FG → Module.FinitePresentation R I) (b : R) :
    (LinearMap.ker (LinearMap.mulRight R b)).FG := by
  set I : Ideal R := Submodule.span R {b}
  have hfp : Module.FinitePresentation R I := h I (Submodule.fg_span_singleton b)
  let f : R →ₗ[R] I := LinearMap.codRestrict I (LinearMap.mulRight R b)
    (fun r => by simpa using Submodule.smul_mem I r (Submodule.mem_span_singleton_self b))
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨a, rfl⟩
  have := Module.FinitePresentation.fg_ker f hsurj
  rwa [LinearMap.ker_codRestrict] at this

end R_223.P87

open R_223.P72 R_223.P87 in
/-- **`RING_000223` is not left coherent**: the left annihilator of `A = ∑ₖ Xᵏ E_{2k,2k}` is not
finitely generated. -/
@[dart_ring_property]
theorem not_P_87_left_R_223 : ¬ P_87.left R_223 := fun h =>
  not_fg_ker_left (fg_ker_mulRight_of_coherent h A)

open R_223.P72 R_223.P87 in
/-- **`RING_000223` is not right coherent**: the right annihilator of `A = ∑ₖ Xᵏ E_{2k,2k}` is
not finitely generated. -/
@[dart_ring_property]
theorem not_P_87_right_R_223 : ¬ P_87.right R_223 := fun h =>
  not_fg_ker_right (fg_ker_mulRight_of_coherent h (MulOpposite.op A))

end DartLean
