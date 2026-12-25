module

public import DartLean.Slop.Products.EventuallyPeriodic
public import DartLean.Attributes
public import Mathlib.Algebra.Ring.Rat

@[expose] public section

/-! # DART `RING_000231`: eventually periodic sequences in `ℚ`

DART's description: *"`R` is the subring of `∏_{i=0}^∞ ℚ` consisting of elements that are
eventually periodic."*  This is `EvPeriodic ⊤`, whose condition on the values is void
(`R_231.mem_iff`). -/

namespace DartLean

/-- DART `RING_000231`: the eventually periodic rational sequences. -/
@[implicit_reducible]
def R_231 := ↥(EvPeriodic (⊤ : Subring ℚ))

theorem R_231.mem_iff {a : ℕ → ℚ} :
    a ∈ EvPeriodic (⊤ : Subring ℚ) ↔ ∃ n, 0 < n ∧ ∃ N, ∀ i ≥ N, a (i + n) = a i := by
  simp [mem_evPeriodic]

instance : CommRing R_231 := inferInstanceAs (CommRing ↥(EvPeriodic (⊤ : Subring ℚ)))

instance : Nontrivial R_231 := inferInstanceAs (Nontrivial ↥(EvPeriodic (⊤ : Subring ℚ)))

attribute [dart_ring] R_231

end DartLean
