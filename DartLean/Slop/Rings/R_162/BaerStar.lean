module

public import DartLean.Slop.BaerStar.AWStar
public import DartLean.Slop.Rings.R_162.Def

@[expose] public section

/-! # `R_162`'s AW\*-factor `S` as a Baer \*-ring: GC and `LP ~* RP`

For DaRT's `RING_000162` parameter `prm : R_162.Param` (an AW\*-factor of type II_f, Kaplansky
1951), the algebra `prm.S` is a Baer \*-ring (Kaplansky Thm 2.3) satisfying (SR) and the (weak)
EP-axiom, hence (Berberian 12.13, 13.12) the parallelogram law and generalized comparability for
\*-equivalence; being a factor, any two projections are comparable; and, having no abelian
projections (type II), `LP(x) ~* RP(x)` for every `x` (Berberian 21.44 / 14.31, continuous case,
`DartLean/Slop/BaerStar/LPRP.lean`).  Kaplansky's equivalence `~` (p. 239) is `SEquiv`
(`BaerStar.sEquiv_iff_projEquiv`).
-/

namespace DartLean

open BaerStar

namespace R_162.Param

variable (prm : R_162.Param)

theorem isBaerStarRing : IsBaerStarRing prm.S := isBaerStarRing_of_isAWStarAlgebra prm.awstar

theorem srAxiom : SRAxiom prm.S := srAxiom_of_cstarAlgebra

theorem weakEPAxiom : WeakEPAxiom prm.S := weakEPAxiom_of_isAWStarAlgebra prm.awstar

theorem axiomH : AxiomH prm.S := axiomH_of_isAWStarAlgebra prm.awstar

theorem hasGC : HasGC prm.S := hasGC_of_isAWStarAlgebra prm.awstar

theorem noAbelianProj : NoAbelianProj prm.S :=
  noAbelianProj_of_isAWStarAlgebra prm.awstar prm.typeII.1

/-- Any two projections of `S` are comparable for \*-equivalence. -/
theorem sle_or_sle {e f : prm.S} (he : IsStarProjection e) (hf : IsStarProjection f) :
    SLE e f ∨ SLE f e :=
  sle_or_sle_of_isFactor prm.awstar prm.factor he hf

/-- `LP(x) ~* RP(x)` in `S` (Berberian 21.44 / 14.31). -/
theorem sequiv_lp_rp {x p q : prm.S} (hp : IsLP x p) (hq : IsRP x q) : SEquiv p q :=
  sequiv_lp_rp_of_isAWStarAlgebra prm.awstar prm.typeII.1 hp hq

end R_162.Param

end DartLean
