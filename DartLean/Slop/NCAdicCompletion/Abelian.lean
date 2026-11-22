module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_16
public import DartLean.Slop.Rings.R_119.P_generated

/-! # `MP_13` fails for every property forcing Abelian-ness that `ℚ⟨x, y⟩` has

`R = ℚ⟨x, y⟩` (`R_165`) and `I = ker (R ↠ R_119)`, with `R_119 = ℚ⟨x,y⟩/(xy - 1)` (Jacobson's
algebra), where `1 - yx` is a non-central idempotent. Idempotents lift along `R̂ ↠ R ⧸ I ≅ R_119`
and surjections carry central elements to central elements, so `R̂` is not Abelian. Hence any `P`
with `P ⇒ P_40` and `P R_165` fails `MP_13` (`not_MP_13_of_imp_P_40`, the Abelian analogue of
`not_MP_13_of_imp_P_41`); e.g. Armendariz (`P_155`, via `T_576`).
-/

@[expose] public section

universe u

namespace DartLean

/-- **Abelian-forcing properties of `ℚ⟨x,y⟩` fail `MP_13`.** If `P` implies Abelian (`P_40`: all
idempotents central) and `ℚ⟨x,y⟩ = R_165` has `P`, then `P` is not preserved by `I`-adic
completion: complete `R_165` at `I = ker (R_165 ↠ R_119)`. -/
theorem not_MP_13_of_imp_P_40 {P : RingProperty}
    (h40 : ∀ (A : Type u) [Ring A], P.left A → P_40.left A) (h165 : P.left (ULift.{u} R_165)) :
    ¬ MP_13.{u} P := by
  obtain ⟨f, hf⟩ := ImageOf.ulift.{0, u} RR_16
  refine not_MP_13_of_surjective_descent f hf h165
    fun A _ g hg _ hlift hA ↦ not_P_40_R_119 (P_40.ulift_iff.mp ?_)
  have hA' := h40 A hA
  intro e he y
  obtain ⟨x, hx, rfl⟩ := hlift e he
  obtain ⟨z, rfl⟩ := hg y
  rw [← map_mul, ← map_mul, hA' x hx z]

end DartLean
