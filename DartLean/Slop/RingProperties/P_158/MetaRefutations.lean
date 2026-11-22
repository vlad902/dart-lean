module

public import DartLean.Slop.RingTheorems.T_472
public import DartLean.Slop.NCAdicCompletion.DedekindFinite
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.Slop.RingProperties.P_158.Def
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_158`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- **`PROP_000158` (IC) fails `METAPROP_000013` (`I`-adic completions)** over noncommutative rings.
DaRT-unrecorded. It forces Dedekind-finiteness (`T_472`: IC ⇒ Dedekind finite), and `ℚ⟨x,y⟩ =
R_165` (a domain) has it, but the completion of `R_165` at `ker (R_165 ↠ R_119)` maps onto
Jacobson's algebra `R_119` with kernel in the Jacobson radical, so is not Dedekind finite
(`not_MP_13_of_imp_P_41`). -/
@[dart_metaproperty]
theorem not_MP_13_P_158.{u} : ¬ MP_13.{u} P_158 :=
  not_MP_13_of_imp_P_41 (fun _ _ h ↦ T_472 h) (P_158.ulift_iff.mpr P_158_R_165)

end DartLean
