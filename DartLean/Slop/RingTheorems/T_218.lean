module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.QuasiFrobenius.PFRing
public import DartLean.Slop.RingTheorems.T_216
public import DartLean.Slop.RingTheorems.T_240

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000218`: "ring is orthogonally finite AND ring is self-injective on the right ===> ring
is semiperfect".

Self-injectivity is read *left*-handedly per this repo's convention; "orthogonally finite"
(`P_39`) and "semiperfect" (`P_25`) are `SymmetricRingProperty`s, so this is the exact mirror of
DART's statement.

**Chain** reusing `T_216`/`T_240` instead of redeveloping Utumi's theorem:

* **`P_48 R` (semipotent / `I₀`).** A left self-injective ring is semipotent outright —
  `isSemipotentRing_of_injective` in `DartLean/Slop/QuasiFrobenius/PFRing.lean` (Utumi: self-injective ⟹
  semiregular ⟹ semipotent), repackaged into DART's ideal-quantified phrasing of `P_48` by
  `isSemipotentRing_iff`. Orthogonal finiteness is not needed for this half.
* **`P_85.left R` (finite left uniform dimension).** This is exactly `T_216` (`LOG_000216`),
  applied to the given `P_39 R` and `P_80.left R`.

`T_240` (`LOG_000240`, Nicholson: semipotent ∧ finite uniform dimension on either side ⟹
semiperfect) then closes the goal directly. -/
@[dart_ring_theorem]
theorem T_218 : P_39 R ∧ P_80.left R → P_25 R := by
  rintro ⟨horth, hinj⟩
  have h48 : P_48 R := isSemipotentRing_iff.mp (isSemipotentRing_of_injective hinj)
  have h85 : P_85.left R := T_216 ⟨horth, hinj⟩
  exact T_240 ⟨h48, Or.inl h85⟩

end DartLean
