module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_35.Properties
public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.Slop.RingRelations.RR_16
public import DartLean.Slop.Rings.R_119.Properties
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.RingProperties.P_41.Def
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

/-! # Hand-written refutations for `P_41` (Dedekind finite) -/

namespace DartLean

/-- `M₂(R_35)` is not Dedekind finite: Shepherdson's `A B = I₂` but `B A ≠ I₂`. -/
theorem not_P_41_matrix_R_35 : ¬ P_41 (Matrix (Fin 2) (Fin 2) R_35) := by
  dsimp [P_41]
  intro h
  exact B_mul_A_35_ne_one (mul_eq_one_symm DartLean.R_35.Cop.Am_mul_Bm)

/-- DaRT: `PROP_000041` does not satisfy `METAPROP_000002`, example `RING_000035`
(Shepherdson, `CITE_000575`): `R_35` is a domain, hence Dedekind finite (`P_41_R_35`), while
`M₂(R_35)` is not (`not_P_41_matrix_R_35`). -/
@[dart_metaproperty]
theorem not_MP_2_P_41.{u} : ¬ MP_2.{u} P_41 :=
  (MatrixPatterns.matrixRingOf (B := R_35) (n := 2) (by norm_num)).not_MP_2
    (P_41.ulift_iff.mpr P_41_R_35)
    (fun h => not_P_41_matrix_R_35 (P_41.ulift_iff.mp h))

/-- **`PROP_000041` (Dedekind finite) fails `METAPROP_000013` (`I`-adic completions)** over
noncommutative rings.  DaRT-unrecorded.  `R = ℚ⟨x, y⟩` (`R_165`, a domain, so Dedekind finite)
and `I = ker (R ↠ R_119)` with `R_119 = ℚ⟨x,y⟩/(xy - 1)` not Dedekind finite.  Dedekind-finiteness
descends along `R̂ ↠ R ⧸ I` because its kernel lies in `J(R̂)`
(`NCAdicCompletion.isDedekindFiniteMonoid_of_surjective`), so `R̂` is not Dedekind finite.
(For commutative `R` MP_13 holds trivially: `R̂` is commutative.) -/
@[dart_metaproperty]
theorem not_MP_13_P_41.{u} : ¬ MP_13.{u} P_41 := by
  obtain ⟨f, hf⟩ := ImageOf.ulift.{0, u} RR_16
  refine not_MP_13_of_surjective_descent f hf (P_41.ulift_iff.mpr P_41_R_165)
    fun A _ g hg hker _ hA ↦ not_P_41_R_119 (P_41.ulift_iff.mp ?_)
  have : IsDedekindFiniteMonoid A := hA
  exact NCAdicCompletion.isDedekindFiniteMonoid_of_surjective g hg hker

end DartLean
