module

public import DartLean.Slop.Rings.R_100017.Def
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.RingTheorems.T_496
public import DartLean.Slop.NewMetaProperties.Special

@[expose] public section

/-! # `R_100017 = M₂(B) × M₂(B)ᵐᵒᵖ`: properties

`R_100017` is involutive via the exchange involution (`DartLean.prod_op_P_163`), hence
anti-automorphic. -/

namespace DartLean

theorem P_163_R_100017 : P_163 R_100017 := DartLean.prod_op_P_163 R_100017.QC

theorem P_162_R_100017 : P_162 R_100017 := T_496 P_163_R_100017

end DartLean
