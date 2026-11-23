module

public import DartLean.Slop.Rings.R_134.Def
public import DartLean.Slop.RingTheorems.T_100448
public import DartLean.Slop.Rings.R_134.Subsets
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # The prime radical and the nilpotents of `RING_000134`

Both equal the Jacobson radical `(a, b)` (`R_134_jacobson_eq`): the radical is nilpotent
(`P_21_R_134`, `T_100448`) and the ring is 2-primal (`T_100030`). -/

namespace DartLean

/-- The prime radical of `R_134`: its Jacobson radical, which is nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_134_primeRadical_eq :
    (primeRadical R_134 : Set R_134) = (Ideal.span {R_134.a, R_134.b} : Set R_134) :=
  (T_100448 P_21_R_134).symm.trans (congrArg SetLike.coe R_134_jacobson_eq)

end DartLean
