module

public import DartLean.Slop.Rings.R_22.P_generated
public import DartLean.Slop.RingTheorems.T_100448

@[expose] public section

/-! # The prime radical and the nilpotents of `RING_000022`

Both equal the Jacobson radical `(y)` (`R_22.R_22_jacobson_eq`): the radical is nilpotent
(`P_21_R_22`, `T_100448`) and the ring is 2-primal (`P_34_R_22`, `T_100030`). -/

namespace DartLean

namespace R_22

/-- The prime radical of `R_22`: its Jacobson radical, which is nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_22_primeRadical_eq :
    (primeRadical R_22 : Set R_22) = (Ideal.span ({y} : Set R_22) : Set R_22) :=
  (T_100448 P_21_R_22).symm.trans (congrArg SetLike.coe R_22_jacobson_eq)

/-- The nilpotents of `R_22`: its prime radical, `R_22` being 2-primal (`T_100030`). -/
@[dart_ring_fact]
theorem R_22_nilpotents_eq : nilpotents R_22 = (Ideal.span ({y} : Set R_22) : Set R_22) :=
  (T_100030 P_34_R_22).symm.trans R_22_primeRadical_eq

end R_22

end DartLean
