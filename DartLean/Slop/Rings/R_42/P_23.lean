module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_42.Def

@[expose] public section

namespace DartLean

/-! ## `R_42` is local

`R_42 prm = k[[x]] ⊕ k[[x]]·y` is `TrivSqZeroExt (PowerSeries k) (Tail k)` (Lam's model, the
**adopted** reading of DaRT `RING_000042`; see `DartLean/Slop/Rings/R_42/Def.lean`).  A trivial
extension `TrivSqZeroExt D M` is local exactly when its base `D` is: `x` is a unit iff `x.fst` is
(`TrivSqZeroExt.isUnit_iff_isUnit_fst`), so `a + b = 1` in `R` gives `a.fst + b.fst = 1` in
`D = k⟦X⟧`, and `k⟦X⟧` is local (it's a discrete valuation ring, `IsDiscreteValuationRing.instIsLocalRing`).

DaRT records `PROP_000023` (local) `has_on_left = has_on_right = True` for `RING_000042`, matching
`P_23`'s symmetric type: one theorem, both sides recorded via `P_23.symmetric`. -/

/-- **`PROP_000023` ("local") holds for `RING_000042`.** -/
@[dart_ring_property]
theorem P_23_R_42 (prm : R_42.Param.{u}) : P_23 (R_42 prm) := by
  change IsLocalRing (R_42.Lam prm.k)
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one (fun {a b} hab => ?_)
  have hab' : a.fst + b.fst = 1 := by
    rw [← TrivSqZeroExt.fst_add, hab, TrivSqZeroExt.fst_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab' with h | h
  · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)
  · exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h)

end DartLean
