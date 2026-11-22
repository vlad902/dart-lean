module

public import DartLean.Slop.Rings.R_134.P_generated
public import DartLean.Slop.RingTheorems.T_100448

@[expose] public section

/-! # The prime radical and the nilpotents of `RING_000134`

Both equal the Jacobson radical `(a, b)` (`R_134_jacobson_eq`): the radical is nilpotent
(`P_21_R_134`, `T_100448`) and the ring is 2-primal (`P_34_R_134`, `T_100030`). -/

namespace DartLean

/-- The prime radical of `R_134`: its Jacobson radical, which is nilpotent (`T_100448`). -/
@[dart_ring_fact]
theorem R_134_primeRadical_eq :
    (primeRadical R_134 : Set R_134) = (Ideal.span {R_134.a, R_134.b} : Set R_134) :=
  (T_100448 P_21_R_134).symm.trans (congrArg SetLike.coe R_134_jacobson_eq)

/-- The nilpotents of `R_134`: its prime radical, `R_134` being 2-primal (`T_100030`). -/
@[dart_ring_fact]
theorem R_134_nilpotents_eq : nilpotents R_134 = (Ideal.span {R_134.a, R_134.b} : Set R_134) :=
  (T_100030 P_34_R_134).symm.trans R_134_primeRadical_eq

end DartLean
