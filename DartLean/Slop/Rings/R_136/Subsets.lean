module

public import DartLean.Slop.Rings.R_136.Basic
public import DartLean.Ring

@[expose] public section

namespace DartLean

/-- **The maximal ideal of `RING_000136`** (germs of holomorphic functions at `0 ∈ ℂⁿ`): the
germs vanishing at the origin. -/
@[dart_ring_fact]
theorem R_136_maximalIdeal_eq (prm : R_136.Param) :
    IsLocalRing.maximalIdeal (R_136 prm) = RingHom.ker (R_136.eval prm.n) :=
  R_136.maximalIdeal_eq

/-- **The Jacobson radical of `RING_000136`** is its maximal ideal: the germs vanishing at the
origin. -/
@[dart_ring_fact]
theorem R_136_jacobson_eq (prm : R_136.Param) :
    Ring.jacobson (R_136 prm) = RingHom.ker (R_136.eval prm.n) :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R_136 prm)).trans (R_136_maximalIdeal_eq prm)

/-- A germ is a unit iff its value at the origin is nonzero. -/
theorem R_136_mem_units_iff (prm : R_136.Param) (x : R_136 prm) :
    x ∈ units (R_136 prm) ↔ R_136.eval prm.n x ≠ 0 :=
  R_136.isUnit_iff (n := prm.n) (x := x)

/-- `units (R_136 prm)` as a set (`R_136_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_136_units_eq (prm : R_136.Param) :
    (units (R_136 prm) : Set (R_136 prm)) = {x : R_136 prm | R_136.eval prm.n x ≠ 0} :=
  Set.ext fun y => R_136_mem_units_iff (x := y)

end DartLean
