module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.RR_16
public import DartLean.Slop.Rings.R_165.Properties
public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.Slop.Rings.R_119.Properties
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Hand-written refutations for `P_42` -/

namespace DartLean

/-- **`PROP_000042` (stably finite) fails `METAPROP_000013` (`I`-adic completions)** over
noncommutative rings.  DaRT-unrecorded.  `R = ℚ⟨x, y⟩` (`R_165`, stably finite) and
`I = ker (R ↠ R_119)`: `R_119 = ℚ⟨x,y⟩/(xy - 1)` is not Dedekind finite, Dedekind-finiteness
descends along `R̂ ↠ R ⧸ I` (kernel in `J(R̂)`), so `R̂` is not even Dedekind finite.  No matrix
argument is needed.  (For commutative `R` MP_13 holds: commutative rings are stably finite.) -/
@[dart_metaproperty]
theorem not_MP_13_P_42.{u} : ¬ MP_13.{u} P_42 := by
  obtain ⟨f, hf⟩ := ImageOf.ulift.{0, u} RR_16
  refine not_MP_13_of_surjective_descent f hf (P_42.ulift_iff.mpr P_42_R_165)
    fun A _ g hg hker _ hA ↦ not_P_41_R_119 (P_41.ulift_iff.mp ?_)
  have : IsStablyFiniteRing A := hA
  exact NCAdicCompletion.isDedekindFiniteMonoid_of_surjective g hg hker

end DartLean
