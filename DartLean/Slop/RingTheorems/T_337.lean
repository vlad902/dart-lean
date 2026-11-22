module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.RingTheorems.T_1
public import DartLean.Slop.RingTheorems.T_112
public import DartLean.Slop.RingTheorems.T_195
public import DartLean.Slop.RingTheorems.T_325

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000337` (no citation recorded upstream): *"ring is Jacobson AND ring is commutative
`===>` ring is rad-nil."*

Raw DART: `hyps = ring_deduced("has",0,125) AND ring_deduced("has",0,1)`,
`concs = ring_deduced("has",0,128)`, all side code `0`. `P_1` (commutative), `P_125` (Jacobson)
and `P_128` (rad-nil) are all `SymmetricRingProperty`s, so no `.left`/`.right` decoration is
needed anywhere.

**Chain**, composing four already-proved theorems, exactly the `derived_from` set:

1. `T_1` (`LOG_000001`, commutative ⟹ duo on both sides) turns `P_1 R` into
   `P_84.left R ∧ P_84.right R`.
2. `T_112` (`LOG_000112`, duo on the left or right ⟹ semicommutative) consumes either disjunct
   to give `P_32 R`.
3. `T_195` (`LOG_000195`, semicommutative ⟹ 2-primal) turns `P_32 R` into `P_34 R`.
4. `T_325` (`LOG_000325`, 2-primal AND Jacobson ⟹ rad-nil) combines `P_34 R` with the given
   `P_125 R` to close the goal.

Note `T_325`'s own proof actually discards its `P_34` hypothesis (Jacobson alone forces
`J(R) = Nil(R)` once commutativity — bundled into `P_125`/`P_128` being `commutative_only`
properties — is in play), so step 3 above is not load-bearing for *this* rule's truth, only for
literally reproducing the `derived_from` chain. -/
@[dart_ring_theorem]
theorem T_337 : P_125 R ∧ P_1 R → P_128 R := by
  rintro ⟨hjac, hcomm⟩
  have hduo := T_1 hcomm
  have hsc : P_32 R := T_112 (Or.inl hduo.1)
  have h2p : P_34 R := T_195 hsc
  exact T_325 ⟨h2p, hjac⟩

end DartLean
