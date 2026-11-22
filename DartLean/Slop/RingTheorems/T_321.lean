module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.RingProperties.P_114.Def
public import DartLean.RingProperties.P_123.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000321`: *"ring is commutative AND ring is unique factorization domain `<==>`
ring is ACC principal on the left and right AND ring is GCD domain AND ring is commutative."*

**Sides.** `P_88` (ACC on principal ideals) is a plain (non-symmetric) `RingProperty` and carries
DART side code `1` ("on the left and right"), formalized here as `P_88.left R ∧ P_88.right R`.
`P_1`, `P_114` and `P_123` are `SymmetricRingProperty`s (side code `0`).  Since commutativity is a
conjunct on both sides of the `↔`, the two sides of `P_88` collapse into each other via
`RingProperty.left_iff_right_of_isMulCommutative`, so the "left and right" is no extra content.

**The bridge to Mathlib.** `P_88.left R` is spelled `WellFoundedGT {I : Ideal R // I.IsPrincipal}`,
which is definitionally Mathlib's `{I : Ideal R | I.IsPrincipal}.WellFoundedOn (· > ·)`
(`Set.WellFoundedOn s r` unfolds to `WellFounded` of `r` on the coercion of `s` to a subtype).
That lets both directions of the classical equivalence "ACCP ⟺ `WfDvdMonoid`" over a domain be
imported wholesale:

* `Ideal.setOfPred_isPrincipal_wellFoundedOn_gt` (`WfDvdMonoid` domain ⟹ ACC on principal ideals);
* `WfDvdMonoid.of_setOfPred_isPrincipal_wellFoundedOn_gt` (converse).

**Forward.** A UFD is a `WfDvdMonoid` (`UniqueFactorizationMonoid` extends it) and a GCD monoid
(`UniqueFactorizationMonoid.instIsGCDMonoid`, via `toGCDMonoid`), giving all three conjuncts.

**Backward.** `IsGCDMonoid R` gives `DecompositionMonoid R` (every element is primal), ACC on
principal ideals gives `WfDvdMonoid R`, and Mathlib's instance
`ufm_of_decomposition_of_wfDvdMonoid` concludes `UniqueFactorizationMonoid R`.

(Note the zero ring is excluded on both sides by the `IsDomain` conjunct hidden inside
`P_114`/`P_123`.) -/
@[dart_ring_theorem]
theorem T_321 :
    P_1 R ∧ P_114 R ↔ (P_88.left R ∧ P_88.right R) ∧ P_123 R ∧ P_1 R := by
  dsimp only [P_1, P_114, P_123, P_88, SymmetricRingProperty.coe_apply, RingProperty.left]
  constructor
  · rintro ⟨hcomm, hc2, hdom, hufm⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ := hdom
    have _ := hufm
    have hleft : P_88.left R := Ideal.setOfPred_isPrincipal_wellFoundedOn_gt
    exact ⟨⟨hleft, RingProperty.right_of_isMulCommutative hcomm hleft⟩,
      ⟨hcomm, hdom, inferInstance⟩, hcomm⟩
  · rintro ⟨⟨hacc, hacc2⟩, ⟨hcomm, hdom, hgcd⟩, hc3⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ := hdom
    obtain ⟨inst⟩ := hgcd
    have _ := inst
    have hwf : {I : Ideal R | I.IsPrincipal}.WellFoundedOn (· > ·) := hacc
    have _ : WfDvdMonoid R := WfDvdMonoid.of_setOfPred_isPrincipal_wellFoundedOn_gt hwf
    exact ⟨hcomm, hcomm, hdom, inferInstance⟩

end DartLean
