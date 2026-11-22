module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_69.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000194`: commutative AND domain ⟹ Ore domain (on the left and right).

`P_1 R` is `IsMulCommutative R`, `P_8 R` is `IsDomain R`, and `P_69.left R` is
`IsDomain R ∧ Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`.

The `IsDomain` half of the conclusion is literally the second hypothesis. The Ore condition
comes for free from commutativity via `OreLocalization.oreSetComm`, the instance
`oreSetComm {R} [CommMonoid R] (S : Submonoid R) : OreSet S`: in a commutative monoid the
required common multiple always exists, since `r * s = s * r` already witnesses it. Applying
it to `S := nonZeroDivisors R` gives the Ore set. Commutativity is transported from
`IsMulCommutative R` to an actual `CommRing R` instance so that the `CommMonoid` instance
`oreSetComm` needs is available.

Unlike `T_182` (`LOG_000182`, commutative AND prime ⟹ Ore domain), no `Nontrivial R` side
condition is involved here: Mathlib's `IsDomain` bundles `Nontrivial`, so the hypothesis `P_8 R`
already rules out the zero ring, whereas `T_182`'s elementwise primeness hypothesis `P_9` holds
vacuously there.

Sidedness: DART records the conclusion as "on the left and right" (`side = 1`). `P_69` is a
plain `RingProperty`, so per this repo's convention the statement is the left-handed reading;
the right-handed one follows for any concrete ring by instantiating this theorem at `Rᵐᵒᵖ`
(`P_1` and `P_8` are both `SymmetricRingProperty`, so their hypotheses transport). Under
commutativity the two readings coincide anyway. -/
@[dart_ring_theorem]
theorem T_194 : P_1 R ∧ P_8 R → P_69.left R ∧ P_69.right R := by
  dsimp [P_1, P_8, P_69]
  rintro ⟨hcomm, hdom⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨hdom, ⟨inferInstance⟩⟩

end DartLean
