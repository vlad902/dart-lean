module

public import DartLean.Slop.Rings.R_21.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

/-- The units of `k[x; σ]` are the nonzero constants. -/
theorem R_21_mem_units_iff (prm : R_21.Param.{u}) (f : R_21 prm) :
    f ∈ units (R_21 prm) ↔ ∃ c : prm.k, c ≠ 0 ∧ f = SkewPolynomial.C c :=
  SkewPolynomial.isUnit_iff_eq_C_of_divisionRing (D := prm.k) (f := f)

/-- `units (R_21 prm)` as a set (`R_21_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_21_units_eq (prm : R_21.Param.{u}) :
    (units (R_21 prm) : Set (R_21 prm)) =
      {f : R_21 prm | ∃ c : prm.k, c ≠ 0 ∧ f = SkewPolynomial.C c} :=
  Set.ext fun y => R_21_mem_units_iff (f := y)

/-- DART's `SUBSET_000001` (Jacobson radical) for `RING_000021`: `{0}`.  For `f ≠ 0`, `1 + x f`
has degree `1 + deg f ≥ 1`, so it is not a unit (`SkewPolynomial.natDegree_eq_zero_of_isUnit`). -/
theorem R_21_jacobson_eq (prm : R_21.Param.{u}) : Ring.jacobson (R_21 prm) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf => ?_
  by_contra hf0
  let g : SkewPolynomial prm.k := f
  have hφ := (SkewPolynomial.φ (R := prm.k)).injective
  have hu : IsUnit ((1 : SkewPolynomial prm.k) + SkewPolynomial.X * g) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf SkewPolynomial.X
  have h0 := SkewPolynomial.natDegree_eq_zero_of_isUnit hφ hu
  have hX : (SkewPolynomial.X : SkewPolynomial prm.k) ≠ 0 := fun h => by
    simpa [h] using SkewPolynomial.natDegree_X (R := prm.k)
  have hd := SkewPolynomial.natDegree_mul hφ hX (g := g) hf0
  have hle := SkewPolynomial.natDegree_sub_le ((1 : SkewPolynomial prm.k) + SkewPolynomial.X * g) 1
  rw [add_sub_cancel_left, h0, SkewPolynomial.natDegree_one, hd,
    SkewPolynomial.natDegree_X] at hle
  omega

end DartLean
