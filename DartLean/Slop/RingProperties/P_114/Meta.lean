module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_114.Def
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_114` (unique factorization domain)

DART records `MP_9` (localization), `MP_12` (polynomial rings) and `MP_13` (adic completion,
**false**) for `PROP_000114`.  `PROP_000114` is the *only* property for which DART records
`METAPROP_000013` at all, so its `MP_13` cell (currently **open**, see the docstring at the end
of this file) is the single point of contact between this formalization and DART's own `MP_13`
column.

**`MP_9` (localization).** Both conjuncts of `P_114`'s predicate (`IsDomain R ∧
UniqueFactorizationMonoid R`) already have first-class Mathlib support for localizations:
`IsLocalization.isDomain_of_le_nonZeroDivisors` transports `IsDomain` along any submonoid of
`nonZeroDivisors R` (which `S` is here, since `Nontrivial (Localization S)` forces `0 ∉ S`, and `R`
being a domain makes every nonzero element a nonzerodivisor), and
`instUniqueFactorizationMonoidLocalization`
(`Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization`) is an unconditional instance
`[UniqueFactorizationMonoid M] → UniqueFactorizationMonoid (Localization S)` for any `CommSemiring
M` and any submonoid `S` — no domain/nonzerodivisor hypothesis needed for that half at all. This is
standard commutative algebra (a localization of a UFD is a UFD) and closes essentially by
`infer_instance` once the domain half is in hand.

**`MP_12` (polynomial rings) — Gauss's theorem.** "`R` a UFD `⟹` `R[X]` a UFD" is a landmark
classical result (Gauss; see e.g. Dummit–Foote, *Abstract Algebra*, 3rd ed., §9.3, Cor. 18, or
Lang, *Algebra*, 3rd ed., Ch. IV §2, Thm. 2.3), but Mathlib already has it in full:
`Polynomial.uniqueFactorizationMonoid : [CommRing D] [UniqueFactorizationMonoid D] →
UniqueFactorizationMonoid D[X]` (`Mathlib.RingTheory.Polynomial.UniqueFactorization`) is an
unconditional instance. Domain-ness of `R[X]`
transports via the standard `Polynomial.instIsDomainOfIsCancelAdd` instance (`IsCancelAdd` holds
automatically for any `Ring`). So this closes by `infer_instance` as well. -/

@[dart_metaproperty]
theorem MP_9_P_114 : MP_9 P_114 := by
  dsimp [MP_9, P_114, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hdom, hufm⟩ := h
  refine ⟨inferInstance, ?_, inferInstance⟩
  have h0 : (0 : R) ∉ S := fun h0mem =>
    not_subsingleton (Localization S)
      ((IsLocalization.subsingleton_iff (M := S) (S := Localization S)).mpr h0mem)
  have hle : S ≤ nonZeroDivisors R := by
    intro s hs
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hz => h0 (hz ▸ hs)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Localization S) hle

@[dart_metaproperty]
theorem MP_12_P_114 : MP_12 P_114 := by
  dsimp [MP_12, P_114, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hdom, hufm⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000114`).

`PROP_000114` ("unique factorization domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_114.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_114 : MP_10 P_114 := MP_10_of_isMulCommutative P_114 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000114`).

`PROP_000114` ("unique factorization domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_114.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_114 : MP_8 P_114 := MP_8_of_isMulCommutative P_114 fun ⟨h, _⟩ ↦ h

theorem P_114_qWitness : P_114 QWitness.{u} := by dsimp [P_114]; exact ⟨inferInstance, inferInstance, inferInstance⟩

end DartLean
