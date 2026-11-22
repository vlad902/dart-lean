module

public import DartLean.Ring
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100449` — a local ring with nil Jacobson radical has zero divisors = Jacobson radical

**Citation** (`T_100449/CITE.yaml`): T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM 131, Springer (2001), **Theorem (19.1)** and its proof, pp. 280–281: in a local ring
`R \ U(R) = rad R`. The rest is elementary: a unit is not a zero divisor, and a nilpotent `x` in a
nontrivial ring is one (with `k` least such that `xᵏ = 0`, `xᵏ⁻¹ ≠ 0` kills `x` on both sides);
since `rad R` is nil, every non-unit is nilpotent, so zero divisors = non-units = `rad R`.

**Zero divisors.** The repo's `zeroDivisors R` is the complement of Mathlib's two-sided
`nonZeroDivisors`; DaRT's `SUBSET_000009` is worded one-sidedly. Here the distinction is moot: both
readings equal the non-units, because units are regular on both sides and a nilpotent kills a
nonzero element on both sides.

**Strengthening.** The Lean theorem is the equation `zeroDivisors R = J(R)` (both of DaRT's rows
at once, as in `T_100447`), and
`T_100449_nilpotents` records that the same set is also the set of nilpotents. The hypotheses
cannot simply be dropped: `ℤ_(p)` (local, `J` not nil) has zero divisors `{0} ≠ pℤ_(p)`, and
`ℤ/6` (nil `J = 0`, not local) has zero divisors `{0,2,3,4} ≠ 0`. -/

variable {R : Type u} [Ring R]

/-- In a local ring with nil Jacobson radical, the zero divisors are exactly the Jacobson
radical. -/
theorem zeroDivisors_eq_jacobson_of_P_23_of_P_22 (hl : P_23 R) (hn : P_22 R) :
    zeroDivisors R = (Ring.jacobson R : Set R) := by
  have _ : IsLocalRing R := hl
  have hJ : ∀ x : R, x ∈ Ring.jacobson R ↔ ¬ IsUnit x := fun x => by
    rw [IsLocalRing.jacobson_eq_nonunitsIdeal]; exact IsLocalRing.mem_nonunitsIdeal
  rw [zeroDivisors_eq_compl_units_of_nonunits_nilpotent fun x hx => hn x ((hJ x).mpr hx)]
  ext x
  exact (hJ x).symm

/-- **T_100449**: in a local ring (`PROP_000023`) with nil Jacobson radical (`PROP_000022`), the zero
divisors are the Jacobson radical. -/
@[dart_ring_theorem]
theorem T_100449 : P_23 R ∧ P_22 R → zeroDivisors R = (Ring.jacobson R : Set R) :=
  fun ⟨hl, hn⟩ => zeroDivisors_eq_jacobson_of_P_23_of_P_22 hl hn

/-- In the setting of **T_100449** the Jacobson radical is also the set of nilpotents (so such a ring
is rad-nil, `PROP_000128`). -/
theorem T_100449_nilpotents (hl : P_23 R) (hn : P_22 R) :
    nilpotents R = (Ring.jacobson R : Set R) := by
  have _ : IsLocalRing R := hl
  ext x
  refine ⟨fun hx => ?_, fun hx => hn x hx⟩
  rw [SetLike.mem_coe, IsLocalRing.jacobson_eq_nonunitsIdeal]
  exact IsLocalRing.mem_nonunitsIdeal.mpr fun hu => (hx : IsNilpotent x).not_isUnit hu

end DartLean
