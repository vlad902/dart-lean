module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.Slop.RingRelations.RR_16
public import DartLean.Slop.Rings.R_119.P_generated
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.RingProperties.P_40.Def
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_40`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- **`PROP_000040` (Abelian) fails `METAPROP_000013` (`I`-adic completions)** over
noncommutative rings.  DaRT-unrecorded.  `R = ℚ⟨x, y⟩` (`R_165`, a domain, so Abelian) and
`I = ker (R ↠ R_119)` (Jacobson's `ℚ⟨x,y⟩/(xy - 1)`, where `1 - yx` is a non-central idempotent).
Idempotents lift along the surjection `R̂ ↠ R ⧸ I ≅ R_119`, and a surjection carries central
elements to central elements, so `R̂` is not Abelian (`not_MP_13_of_surjective_descent`).
(For commutative `R` MP_13 holds trivially: `R̂` is commutative.) -/
@[dart_metaproperty]
theorem not_MP_13_P_40.{u} : ¬ MP_13.{u} P_40 := by
  obtain ⟨f, hf⟩ := ImageOf.ulift.{0, u} RR_16
  refine not_MP_13_of_surjective_descent f hf (P_40.ulift_iff.mpr P_40_R_165)
    fun A _ g hg _ hlift hA ↦ not_P_40_R_119 (P_40.ulift_iff.mp ?_)
  intro e he y
  obtain ⟨x, hx, rfl⟩ := hlift e he
  obtain ⟨z, rfl⟩ := hg y
  rw [← map_mul, ← map_mul, hA x hx z]

end DartLean
