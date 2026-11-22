module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.Dimension.Catenary

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000352`: *"ring is Cohen-Macaulay `===>` ring is Noetherian on the left and right
AND ring is universally catenary."*

`P_117` (Cohen-Macaulay) and `P_132` (universally catenary) are `commutative_only`
`SymmetricRingProperty`s carrying side code `0`; `P_64` (Noetherian) carries DART's side code `1`
("on the left and right"), which this repo spells as the conjunction `P_64.left R ∧ P_64.right R`.
Since `P_117` supplies commutativity, the two sides coincide
(`RingProperty.left_iff_right_of_isMulCommutative`), and the Noetherian conjunct is literally the
first half of `P_117` — so all the content is in universal catenarity.

**Citation.** DART records `citation: []` for this rule, i.e. it asserts it with no reference at
all. The statement is Matsumura, *Commutative Ring Theory*, Theorem 17.9 ("any quotient of a CM
ring is universally catenary", p. 137), which is strictly stronger than what DART states here;
Matsumura derives it from Theorem 17.4 (the dimension formula `ht I + dim A/I = dim A` in a CM
local ring, hence `ht P - ht Q = ht(P/Q)`, i.e. catenary) and Theorem 17.7 (`A` CM ⟹ `A[X]` CM).
The Lean proof follows that route exactly; see `DartLean/Slop/Dimension/Catenary.lean`, which builds
`isUniversallyCatenaryRing_of_isCohenMacaulayRing` out of PR #26245's dimension formula and
PR #28599's polynomial-ring propagation. -/
@[dart_ring_theorem]
theorem T_352 : P_117 R → P_64.left R ∧ P_64.right R ∧ P_132 R := by
  dsimp only [P_117, P_132, SymmetricRingProperty.ofCommRingProperty,
    SymmetricRingProperty.coe_apply]
  rintro ⟨hcomm, hnoeth, hCM⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hnoeth, RingProperty.right_of_isMulCommutative hcomm hnoeth, hcomm, ?_⟩
  have : IsNoetherianRing R := hnoeth
  have : IsCohenMacaulayRing R := hCM
  exact isUniversallyCatenaryRing_of_isCohenMacaulayRing

end DartLean
