module

public import DartLean.Slop.RingTheorems.T_178
public import DartLean.Slop.RingTheorems.T_223
public import DartLean.Slop.NCAdicCompletion.DedekindFinite
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.Slop.RingTheorems.T_177
public import DartLean.Slop.Rings.R_100215.Def
public import DartLean.RingProperties.P_36.Def
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written refutations for `P_36` -/

namespace DartLean

/-- **`PROP_000036` (symmetric) fails `METAPROP_000013` (`I`-adic completions)** over noncommutative
rings. DaRT-unrecorded. It forces Dedekind-finiteness (`T_178`, `T_177`, `T_223`: symmetric ⇒
reversible ⇒ 2-primal ⇒ Dedekind finite), and `ℚ⟨x,y⟩ = R_165` (a domain) has it, but the
completion of `R_165` at `ker (R_165 ↠ R_119)` maps onto Jacobson's algebra `R_119` with kernel
in the Jacobson radical, so is not Dedekind finite (`not_MP_13_of_imp_P_41`). -/
@[dart_metaproperty]
theorem not_MP_13_P_36.{u} : ¬ MP_13.{u} P_36 :=
  not_MP_13_of_imp_P_41 (fun _ _ h ↦ T_223 (T_177 (T_178 h))) (P_36.ulift_iff.mpr P_36_R_165)

/-- **`PROP_000036` (symmetric) fails `METAPROP_000012` (polynomial rings).** DaRT-unrecorded.
Witness `R_100215.R` (`DartLean/Slop/Rings/R_100215/Def.lean`): a degree-`3`
truncated `𝔽₂`-algebra on `a₀,a₁,a₂,b₀,b₁` (a smaller variant of N.K. Kim and Y. Lee,
*Extensions of reversible rings*, J. Pure Appl. Algebra 185 (2003) 207–223, Example 2.1) that is
symmetric (hence reversible, `T_178`), while in `R[X]` `(a₀+a₁X+a₂X²)(b₀+b₁X) = 0` but
`(b₀+b₁X)(a₀+a₁X+a₂X²) ≠ 0`. -/
@[dart_metaproperty]
theorem not_MP_12_P_36.{u} : ¬ MP_12.{u} P_36 :=
  (show PolynomialRingOf (Polynomial R_100215.R) R_100215.R from
      ⟨RingEquiv.refl _⟩).not_MP_12
    (P_36.ulift_iff.mpr R_100215.p36)
    (fun h => R_100215.not_p35_polynomial (T_178 (P_36.ulift_iff.mp h)))

end DartLean
