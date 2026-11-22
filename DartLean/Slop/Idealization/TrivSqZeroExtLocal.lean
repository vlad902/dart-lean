module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

namespace DartLean

/-! # A trivial square-zero extension of a field is local

`TrivSqZeroExt.isUnit_iff_isUnit_fst` (Mathlib) already reduces unit-ness of `(a, m) : R ⋉ M` to
unit-ness of `a : R`, under `[SMulCommClass R Rᵐᵒᵖ M]`.  Over a field `k`, `IsUnit a ↔ a ≠ 0`, so
every element with nonzero first coordinate is a unit and every element with `a = 0` has `1 - x`
a unit (first coordinate `1`) — i.e. the ring is local.  Shared by `RING_000038`/`RING_000040`
(via `SkewSquareZero.Dual`, whose twisted bimodule already carries `SMulCommClass`) and
`RING_000062` (the untwisted `TrivSqZeroExt ℚ V`, via `IsCentralScalar`). -/

/-- `IsCentralScalar` bridges to the `SMulCommClass` that `TrivSqZeroExt.isUnit_iff_isUnit_fst`
needs, for a **commutative** base ring. -/
instance instSMulCommClass_of_isCentralScalar {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] : SMulCommClass R Rᵐᵒᵖ M where
  smul_comm a c m := by
    rw [← IsCentralScalar.unop_smul_eq_smul c m, ← IsCentralScalar.unop_smul_eq_smul c (a • m),
      smul_smul, smul_smul, mul_comm]

/-- **A trivial square-zero extension of a field is local.** -/
instance instIsLocalRing_trivSqZeroExt {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    [Module kᵐᵒᵖ M] [SMulCommClass k kᵐᵒᵖ M] : IsLocalRing (TrivSqZeroExt k M) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases eq_or_ne x.fst 0 with h | h
    · refine Or.inr ?_
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, h,
        sub_zero]
      exact isUnit_one
    · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h))

end DartLean
