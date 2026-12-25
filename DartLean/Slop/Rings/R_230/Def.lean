module

public import DartLean.Attributes
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-! # DART `RING_000230`: the restricted direct product of `ℚ`'s in `ℤ`'s

DART's description: *"`R` is the subring of `∏_{i=0}^∞ ℚ` consisting of elements for which only
finitely many positions are in `ℚ \ ℤ`."* -/

namespace DartLean

/-- The rational sequences with only finitely many non-integral entries. -/
def R_230.subring : Subring (ℕ → ℚ) where
  carrier := {a | {i | a i ∉ (Int.castRingHom ℚ).range}.Finite}
  one_mem' := Set.finite_empty.subset fun _ hi => hi (one_mem _)
  zero_mem' := Set.finite_empty.subset fun _ hi => hi (zero_mem _)
  add_mem' ha hb := (ha.union hb).subset fun _ hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (add_mem h.1 h.2)
  mul_mem' ha hb := (ha.union hb).subset fun _ hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (mul_mem h.1 h.2)
  neg_mem' ha := ha.subset fun _ hi h => hi (neg_mem h)

theorem R_230.mem_subring {a : ℕ → ℚ} :
    a ∈ R_230.subring ↔ {i | a i ∉ (Int.castRingHom ℚ).range}.Finite := Iff.rfl

/-- DART `RING_000230`: the rational sequences with only finitely many non-integral entries. -/
@[implicit_reducible]
def R_230 := ↥R_230.subring

instance : CommRing R_230 := inferInstanceAs (CommRing ↥R_230.subring)

instance : Nontrivial R_230 := inferInstanceAs (Nontrivial ↥R_230.subring)

attribute [dart_ring] R_230

end DartLean
