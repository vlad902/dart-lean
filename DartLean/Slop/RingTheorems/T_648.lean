module

public import DartLean.Slop.Framework.LocalFamilyProducts

@[expose] public section

/-! # `LOG_000648`: analytically normal rings are analytically unramified

A normal completion is reduced. See Heinzer, Rotthaus and Wiegand,
*Integral Domains inside Noetherian Power Series Rings* (2021), Definitions 3.20
and the remark that follows them. -/

namespace DartLean

@[dart_ring_theorem]
theorem T_648 {R : Type*} [Ring R] (h : P_119 R) : P_120 R :=
  P_120_of_P_119 h

end DartLean
