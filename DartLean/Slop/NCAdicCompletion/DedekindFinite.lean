module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_16
public import DartLean.Slop.Rings.R_119.Properties

/-! # `MP_13` fails for every property forcing Dedekind-finiteness that `ℚ⟨x, y⟩` has

`R = ℚ⟨x, y⟩` (`R_165`) and `I = ker (R ↠ R_119)`, with `R_119 = ℚ⟨x,y⟩/(xy - 1)` (Jacobson's
algebra) not Dedekind finite. The kernel of `R̂ ↠ R ⧸ I ≅ R_119` lies in `J(R̂)`, and
Dedekind-finiteness descends along such surjections
(`NCAdicCompletion.isDedekindFiniteMonoid_of_surjective`), so `R̂` is not Dedekind finite.
Hence any `P` with `P ⇒ P_41` and `P R_165` fails `MP_13` (`not_MP_13_of_imp_P_41`); e.g.
semicommutative, reversible, symmetric, NI, 2-primal, McCoy, IC (all hold for the domain
`R_165`).
-/

@[expose] public section

universe u

namespace DartLean

/-- **Dedekind-finite-forcing properties of `ℚ⟨x,y⟩` fail `MP_13`.** If `P` implies Dedekind
finiteness (`P_41`) and `ℚ⟨x,y⟩ = R_165` has `P`, then `P` is not preserved by `I`-adic
completion: complete `R_165` at `I = ker (R_165 ↠ R_119)`. -/
theorem not_MP_13_of_imp_P_41 {P : RingProperty}
    (h41 : ∀ (A : Type u) [Ring A], P.left A → P_41 A) (h165 : P.left (ULift.{u} R_165)) :
    ¬ MP_13.{u} P := by
  obtain ⟨f, hf⟩ := ImageOf.ulift.{0, u} RR_16
  refine not_MP_13_of_surjective_descent f hf h165
    fun A _ g hg hker _ hA ↦ not_P_41_R_119 (P_41.ulift_iff.mp ?_)
  have : IsDedekindFiniteMonoid A := h41 A hA
  exact NCAdicCompletion.isDedekindFiniteMonoid_of_surjective g hg hker

end DartLean
