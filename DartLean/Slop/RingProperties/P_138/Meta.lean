module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.TauCetiBridge.Excellence
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.RingTheory.Localization.Defs
public import TauCeti.RingTheory.Localization.FractionRing

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_138` (Nagata's N-2, a.k.a. "Japanese")

DART records `MP_9` (localization) for `PROP_000138`. As for `P_137`'s N-1 (see that file's
`Meta.lean`), "N-2 localizes" is classical (Matsumura, *Commutative Ring Theory*; Nagata, *Local
Rings*, Ch. 4 §4 calls this condition "(N-2)" and proves it local, hence localization-stable).

The proof is TauCeti's `isJapanese_of_isLocalization` (Stacks 032G), read through `P_138_iff`. -/

@[dart_metaproperty]
theorem MP_9_P_138 : MP_9 P_138 := by
  intro R _ Sm _ h
  obtain ⟨_, _⟩ := (P_138_iff_exists R).mp h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Sm) (Localization Sm)
    (TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial Sm (Localization Sm))
  exact (P_138_iff _).mpr (TauCeti.Ring.isJapanese_of_isLocalization Sm (Localization Sm))

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000138`).

`PROP_000138` ("N-2") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_138.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_138 : MP_10 P_138 := MP_10_of_isMulCommutative P_138 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000138`).

`PROP_000138` ("N-2") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_138.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_138 : MP_8 P_138 := MP_8_of_isMulCommutative P_138 fun ⟨h, _⟩ ↦ h

/-! ## Products (`MP_5`/`MP_6`) — both REFUTED already at `|ι| = 2` -/

/-- **A field is N-2.**  `K` is its own fraction field (`IsLocalization.atUnits`, every nonzero
divisor of a field being a unit), so a finite extension `L` of `FractionRing K` is a
finite-dimensional `K`-vector space; every `K`-submodule of `L` is then finitely generated, the
integral closure among them. -/
theorem P_138_of_field (K : Type u) [Field K] : P_138.left K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro L _ _ _ _ hfd
  have hunits : ∀ x ∈ nonZeroDivisors K, IsUnit x := fun _ hx =>
    isUnit_iff_ne_zero.2 (nonZeroDivisors.ne_zero hx)
  have hKF : Module.Finite K (FractionRing K) :=
    Module.Finite.equiv (IsLocalization.atUnits K (nonZeroDivisors K) hunits).toLinearEquiv
  have hKL : Module.Finite K L := Module.Finite.trans (FractionRing K) L
  have : IsNoetherian K L := inferInstance
  exact Module.Finite.of_injective (Subalgebra.val (integralClosure K L)).toLinearMap
    Subtype.val_injective

end DartLean
