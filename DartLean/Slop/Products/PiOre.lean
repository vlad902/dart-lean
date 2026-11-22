module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.GroupTheory.OreLocalization.OreSet

@[expose] public section

universe u

open nonZeroDivisors

namespace DartLean

/-!
# Non-zero-divisors and Ore sets of an **arbitrary** product of rings

DART-unrecorded infrastructure for `MP_6` ("stable under arbitrary
products"), used by `PROP_000094` (Ore ring).

Two facts, both valid for a product over an arbitrary — in particular infinite — index type:

* `mem_nonZeroDivisors_pi_iff`: a tuple is a non-zero-divisor of `∏ R_i` **iff** each coordinate
  is a non-zero-divisor of its factor.  The interesting direction uses `Pi.single` to isolate a
  coordinate.
* `piOreSet`: the Ore set structure of `∏ R_i` at its non-zero-divisors, assembled coordinatewise
  from Ore sets of the factors.

The second is the reason the Ore condition behaves *much* better than the chain conditions in
other product-stability arguments: it is a purely **pairwise** condition — given one numerator and one
denominator, produce a common multiple — so verifying it for a tuple only requires picking one
witness per coordinate, with no interaction between coordinates and no bound to keep uniform.
Only `Classical.choice` is needed, never finiteness of the index type.
-/

namespace PiOre

variable {ι : Type u} {R : ι → Type u} [∀ i, Ring (R i)]

/-- **A tuple is a non-zero-divisor of a product iff each of its coordinates is one.**

For `←`, a product annihilating relation is checked coordinatewise.  For `→`, given
`y ∈ R i` with `s i * y = 0`, the tuple `Pi.single i y` is annihilated by `s`, hence zero,
hence `y = 0`; and symmetrically on the other side. -/
theorem mem_nonZeroDivisors_pi_iff (s : ∀ i, R i) :
    s ∈ (∀ i, R i)⁰ ↔ ∀ i, s i ∈ (R i)⁰ := by
  classical
  rw [mem_nonZeroDivisors_iff]
  constructor
  · rintro ⟨hl, hr⟩ i
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have h0 : s * Pi.single i y = 0 := by
        funext j
        by_cases h : j = i
        · subst h; simpa using hy
        · simp [Pi.single_eq_of_ne h]
      simpa using congrFun (hl _ h0) i
    · have h0 : Pi.single i y * s = 0 := by
        funext j
        by_cases h : j = i
        · subst h; simpa using hy
        · simp [Pi.single_eq_of_ne h]
      simpa using congrFun (hr _ h0) i
  · intro h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · funext i; exact (mem_nonZeroDivisors_iff.mp (h i)).1 (y i) (congrFun hy i)
    · funext i; exact (mem_nonZeroDivisors_iff.mp (h i)).2 (y i) (congrFun hy i)

/-- The `i`-th coordinate of a non-zero-divisor of `∏ R_j`, as a non-zero-divisor of `R i`. -/
def coord (s : (∀ i, R i)⁰) (i : ι) : (R i)⁰ :=
  ⟨s.val i, (mem_nonZeroDivisors_pi_iff s.val).mp s.property i⟩

/-- A tuple of non-zero-divisors, as a non-zero-divisor of the product. -/
def mk (t : ∀ i, (R i)⁰) : (∀ i, R i)⁰ :=
  ⟨fun i => (t i : R i), (mem_nonZeroDivisors_pi_iff _).mpr fun i => (t i).property⟩

/-- **An arbitrary product of (right) Ore rings is a (right) Ore ring**, at the non-zero-divisors.

Every ingredient of `OreSet` is assembled coordinatewise: the Ore numerator and denominator of
`(r, s)` are the tuples of the coordinatewise ones, the denominator is a non-zero-divisor because
each of its coordinates is (`mem_nonZeroDivisors_pi_iff`), the Ore identity holds because it holds
in each coordinate, and weak cancellability is transported by choosing one cancelling multiplier
per coordinate.

**No finiteness assumption**: `ι` is an arbitrary index type. -/
@[instance_reducible]
noncomputable def piOreSet (R : ι → Type u) [∀ i, Ring (R i)]
    (inst : ∀ i, OreLocalization.OreSet (R i)⁰) : OreLocalization.OreSet (∀ i, R i)⁰ where
  ore_right_cancel r₁ r₂ s h := by
    choose s' hs' using fun i =>
      (inst i).ore_right_cancel (r₁ i) (r₂ i) (coord s i) (congrFun h i)
    exact ⟨mk s', funext fun i => hs' i⟩
  oreNum r s := fun i => (inst i).oreNum (r i) (coord s i)
  oreDenom r s := mk fun i => (inst i).oreDenom (r i) (coord s i)
  ore_eq r s := funext fun i => (inst i).ore_eq (r i) (coord s i)

end PiOre

end DartLean
