module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingTheorems.T_5
public import DartLean.RingTheorems.T_107
public import DartLean.Slop.RingTheorems.T_232

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000345`: *"ring is commutative AND ring is self-injective on the left or right
`===>` ring is commutative AND ring is stable range 1."*

`PROP_000080` (self-injective) carries DART side code `4` ("on the left or right") in the
hypothesis, so it is formalized as the disjunction `P_80.left R ∨ P_80.right R`. `P_1`
(commutative) and `P_27` (stable range 1) both carry side code `0` (`SymmetricRingProperty`s).

**Chain.** Commutative rings are Dedekind-finite: `T_5` (`LOG_000005`, `P_1 → P_42`, commutative
⟹ stably finite) followed by `T_107` (`LOG_000107`, `P_42 → P_41`, stably finite ⟹ Dedekind
finite) turns the `P_1` hypothesis into `P_41`. Feeding that `P_41` together with the disjunctive
self-injectivity hypothesis into `T_232` (`LOG_000232`,
`P_41 ∧ (P_80.left ∨ P_80.right) → P_27`) gives `P_27` directly. The commutative half of the
conclusion is just the hypothesis `P_1` again. -/
@[dart_ring_theorem]
theorem T_345 : P_1 R ∧ (P_80.left R ∨ P_80.right R) → P_1 R ∧ P_27 R := by
  rintro ⟨hcomm, hinj⟩
  refine ⟨hcomm, T_232 ⟨T_107 (T_5 hcomm), hinj⟩⟩

end DartLean
