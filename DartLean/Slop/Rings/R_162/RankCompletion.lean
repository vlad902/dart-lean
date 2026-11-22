module

public import DartLean.Slop.BaerStar.QuotientIso
public import DartLean.Slop.Rings.R_162.Dimension

@[expose] public section

/-! # `R_162 ≅ Ŝ`, the rank completion of the AW\*-factor `S`

For DaRT's `RING_000162` parameter `prm : R_162.Param` (an AW\*-factor `S` of type II_f), `S` is
a Baer \*-ring with the weak EP-axiom, `LP ~* RP` (Berberian 21.44) and a dimension function
(`R_162.Param.dim`), i.e. `prm.baerDimData : BaerDimData prm.S`.  Hence (generic results in
`DartLean/Slop/BaerStar/{RankFunction,Completion,QuotientIso}.lean`):

* `N x = D (LP x)` is a rank function on `S` (E′2);
* its completion `Ŝ = prm.baerDimData.Hat` is a \*-ring into which `S` embeds (E′3), as a right
  ring of quotients (E′4);
* `R_162.Param.hatEquiv : Ŝ ≃+* R_162 prm` over `S` (E′5), so `R_162 prm` is the rank completion
  of `S`, and `Ŝ` is von Neumann regular.
-/

namespace DartLean

open BaerStar

namespace R_162.Param

variable (prm : R_162.Param)

/-- The route-E′ data for `S`: Baer, weak EP, `LP ~* RP`, dimension function. -/
noncomputable def baerDimData : BaerDimData prm.S where
  baer := prm.isBaerStarRing
  weakEP := prm.weakEPAxiom
  lpRp := prm.sequiv_lp_rp
  dim := prm.dim

/-- For `R_162`: `Qʳ_max(S)` is the rank completion `Ŝ` of `S`. -/
noncomputable def hatEquiv : prm.baerDimData.Hat ≃+* R_162 prm :=
  prm.baerDimData.hatEquiv

theorem hatEquiv_toHat (a : prm.S) :
    prm.hatEquiv (prm.baerDimData.toHat a) = MaxRightQuotientRing.ofRing a :=
  prm.baerDimData.hatEquiv_toHat a

/-- The rank completion `Ŝ` of `S` is von Neumann regular. -/
theorem isVonNeumannRegular_hat : IsVonNeumannRegular prm.baerDimData.Hat :=
  prm.baerDimData.isVonNeumannRegular_hat

end R_162.Param

end DartLean
