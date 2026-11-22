module

public import DartLean.Ring
public import DartLean.Slop.RingProperties.P_128.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100447` — a rad-nil ring has nilpotents = Jacobson radical

**Citation.** None: DaRT *defines* `PROP_000128` as `Nil(R) = J(R)`, so transporting a recorded
value between `SUBSET_000003` (nilpotents) and `SUBSET_000001` (Jacobson radical) is the property's
definition unfolded. -/

variable {R : Type u} [Ring R]

/-- **T_100447**: in a rad-nil ring (`PROP_000128`) the nilpotents are the Jacobson radical. -/
@[dart_ring_theorem]
theorem T_100447 : P_128 R → nilpotents R = (Ring.jacobson R : Set R) :=
  fun h => by
    obtain ⟨_, h⟩ := h
    exact h.symm

end DartLean
