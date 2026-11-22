module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.Slop.RingTheorems.T_242
public import DartLean.Slop.RingTheorems.T_243

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000411`: "ring is commutative AND ring is strongly π-regular <==> ring is commutative
AND ring is nil radical AND ring is semiregular".

Derived from rules already formalized in this repo. The content is `T_243`
(`P_46 ∧ P_1 ↔ P_1 ∧ P_22 ∧ P_50`, π-regular ∧ commutative ↔ commutative ∧ nil radical ∧ semiregular);
all that remains is to trade π-regularity (`P_46`) for strong π-regularity (`P_45`) on the left-hand
side, which is exactly the commutative-case equivalence of the two:

* `T_125` (`P_45 → P_46`) gives the forward trade, and needs no commutativity;
* `T_242` (`P_46 ∧ P_1 → P_45`) gives the reverse one, and does use it. -/
@[dart_ring_theorem]
theorem T_411 : P_1 R ∧ P_45 R ↔ P_1 R ∧ P_22 R ∧ P_50 R := by
  constructor
  · rintro ⟨h₁, h₄₅⟩
    exact T_243.mp ⟨T_125 h₄₅, h₁⟩
  · intro h
    exact ⟨h.1, T_242 (T_243.mpr h)⟩

end DartLean
