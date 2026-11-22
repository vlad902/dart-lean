module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingTheorems.T_1
public import DartLean.Slop.RingTheorems.T_42
public import DartLean.Slop.RingTheorems.T_112
public import DartLean.Slop.RingTheorems.T_261

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000320`: "ring is commutative AND ring is semiprimitive ===> ring is reduced".

Derived entirely from rules already formalized in this repo, along the two independent strands
that `T_42` (`P_10 ↔ P_34 ∧ P_11`, reduced ↔ 2-primal ∧ semiprime) needs:

* 2-primal comes from commutativity alone:
  `T_1` (`P_1 → P_84.left`, commutative ⟹ duo) then `T_112` (duo on one side ⟹ semicommutative)
  then `T_195` (semicommutative ⟹ 2-primal).
* semiprime comes from semiprimitivity alone: `T_261` (`P_21 ∧ P_11 ↔ P_6`, nilpotent radical ∧
  semiprime ↔ semiprimitive), read right-to-left and projected onto its second component.

Note that neither strand uses both hypotheses, so this rule is strictly weaker than the pair of
facts it is assembled from — commutative ⟹ 2-primal and semiprimitive ⟹ semiprime. -/
@[dart_ring_theorem]
theorem T_320 : P_1 R ∧ P_6 R → P_10 R := by
  rintro ⟨h₁, h₆⟩
  exact T_42.mpr ⟨T_195 (T_112 (Or.inl (T_1 h₁).1)), (T_261.mpr h₆).2⟩

end DartLean
