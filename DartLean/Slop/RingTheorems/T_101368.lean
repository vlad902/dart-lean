module

public import DartLean.Slop.RingTheorems.T_101353
public import DartLean.Slop.RingTheorems.T_100746
public import DartLean.Slop.RingTheorems.T_165
public import DartLean.Slop.RingTheorems.T_89

@[expose] public section

universe u

namespace DartLean

/-! # `T_101368` — top simple ∧ left FI-injective ⟹ left continuous

**Proof** (composes existing rules).  Split on whether `R` is left
uniform (`P_105.left`).

* *Not left uniform.*  `T_101353` (top simple ∧ FI (L) ∧ ¬ uniform (L) ⟹ SI (L)) makes `R` left
  self-injective, and `T_89` (SI (L) ⟹ continuous (L)) finishes.
* *Left uniform.*  Then `R` has finite left uniform dimension (`T_165`), and `T_100746_left`
  (FI (L) ∧ finite uniform dimension (L) ⟹ continuous (L)) finishes; top simplicity is not used
  in this branch.

No published source is known.
-/

/-- `T_101368`: top simple ∧ FI-injective (L) ⟹ continuous (L). -/
@[dart_ring_theorem]
theorem T_101368 {R : Type u} [Ring R] : P_29 R ∧ P_108.left R → P_92.left R := by
  rintro ⟨h29, h108⟩
  by_cases h105 : P_105.left R
  · exact T_100746_left ⟨h108, T_165 h105⟩
  · exact T_89 (T_101353 ⟨h29, h108, h105⟩)

end DartLean
