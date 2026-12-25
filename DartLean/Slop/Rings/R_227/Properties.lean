module

public import DartLean.Slop.Rings.R_227.Subsets
public import DartLean.Slop.RingProperties.P_100.Def
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-! # `R_227`: ring-property facts -/

namespace DartLean

section

/-- `RING_000227` is countable: a periodic sequence is determined by the finite
list of its values over one period. -/
instance R_227_countable : Countable R_227 := by
  have hsub : (PeriodicSeq ℚ : Set (ℕ → ℚ)) ⊆
      Set.range fun (l : List ℚ) (i : ℕ) => l.getD (i % l.length) 0 := by
    rintro a ⟨n, hn, ha⟩
    refine ⟨(List.range n).map a, funext fun i => ?_⟩
    have hi : i % n < n := Nat.mod_lt i hn
    simp [hi, ha.map_mod_nat i]
  exact ((Set.countable_range _).mono hsub).to_subtype

end

section

/-- `RING_000227` has zero socle (`PROP_000100` fails). -/
@[dart_ring_property]
theorem not_P_100_left_R_227 : ¬ P_100.left R_227 := fun h => h R_227_socle_eq

end

end DartLean
