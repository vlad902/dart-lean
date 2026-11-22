module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Excellence.Excellence
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000359`: *"ring is Noetherian on the left and right AND ring is complete local
`===>` ring is excellent."*  (Stacks
[07QW](https://stacks.math.columbia.edu/tag/07QW)(2): *Noetherian complete local rings are
excellent*.)

`P_64` (Noetherian) is a plain `RingProperty`, and DART tags it with side code `1`
("on the left and right"), which this repo formalizes as `P_64.left R ∧ P_64.right R`.  `P_143`
(complete local) and `P_136` (excellent) are `SymmetricRingProperty`s — and both are
`commutative_only`, so the two-sided Noetherian hypothesis is not really doing any work beyond
`IsNoetherianRing R`.

**Mathematical content.**  `P_136 R` is `(IsGrothendieckRing R ∧ IsJ2 R) ∧
IsUniversallyCatenaryRing R`, and each conjunct is discharged by a
named lemma of `DartLean/Slop/Excellence/Excellence.lean`.

* *Universally catenary* — `isUniversallyCatenaryRing_of_isAdicComplete` (Cohen structure theorem
  + Cohen-Macaulay/catenary machinery).
* *G-ring* — `isGrothendieckRing_of_isAdicComplete` (Matsumura Thm 32.3, Stacks 07PX(2)); the
  substance is the 07PS assembly in `DartLean/Slop/Excellence/GeomRegularFibre.lean`.
* *J-2* — `DartLean.IsJ2.of_isAdicComplete` (Stacks 07PJ(2)); the substance is the Nagata-criterion
  assembly in `DartLean/Slop/Excellence/CompleteLocalJ2.lean` (04KM + 032W + 07PI + 07PB + 07PA on top of
  `isJ2_of_forall_finiteType_domain_isJ0`).

`#print axioms DartLean.T_359` reports only `propext, Classical.choice, Quot.sound`. -/
@[dart_ring_theorem]
theorem T_359 : (P_64.left R ∧ P_64.right R) ∧ P_143 R → P_136 R := by
  dsimp [P_64, P_143, P_136]
  rintro ⟨⟨hN, -⟩, hcomm, hloc, hcomplete⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  have := hcomplete
  have : IsNoetherianRing R := hN
  exact ⟨hcomm, ⟨isGrothendieckRing_of_isAdicComplete R, DartLean.IsJ2.of_isAdicComplete R⟩,
    isUniversallyCatenaryRing_of_isAdicComplete R⟩

end DartLean
