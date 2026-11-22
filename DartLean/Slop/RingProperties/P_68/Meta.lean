module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_68.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.RingProperties.P_67.Meta
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

universe u

namespace DartLean

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000068`).

`P_68` is `IsDomain R ∧ IsBezout R`, and a domain has no idempotents besides `0` and `1` (`x * (x - 1) = 0` and no zero
divisors).  A *full* idempotent cannot be `0` (that would force `1 ∈ ⊥`), so `e = 1` and the corner
`eRe` is `R` itself.  See `DartLean.MP_8_of_isDomain`.

Note the fullness hypothesis is genuinely doing work here: without it `e = 0` is legal and `0R0` is
the zero ring, which is not a domain — so the corresponding `MP_7` statement is **false** for this
property. -/
@[dart_metaproperty]
theorem MP_8_P_68 : MP_8 P_68 := MP_8_of_isDomain P_68 fun h ↦ h.1

theorem P_68_qWitness : P_68.left QWitness.{u} := by dsimp [P_68]; exact ⟨inferInstance, inferInstance⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000068`).

A localization of a Bézout domain is a Bézout domain (Bourbaki, *Commutative Algebra*, Ch. VII §1;
Fuchs–Salce, *Modules over Non-Noetherian Domains*, Ch. III).  Both conjuncts come for free:

* `IsDomain (Localization S)` from `IsLocalization.isDomain_of_le_nonZeroDivisors`, whose
  hypothesis `S ≤ R⁰` is exactly what `MP_9`'s `Nontrivial (Localization S)` supplies in a domain
  (`le_nonZeroDivisors_of_nontrivial_localization`);
* `IsBezout (Localization S)` from `IsBezout.of_localization` (`P_67/Meta.lean`), which is where
  the actual content lives.

Unlike `MP_9_P_67`, here the `Nontrivial (Localization S)` hypothesis is *genuinely used*: with
`0 ∈ S` the localization is the zero ring, which is Bézout but not a domain.  This is the same
degenerate-only failure mode as `P_111`/`P_127`. -/
@[dart_metaproperty]
theorem MP_9_P_68 : MP_9 P_68 := by
  dsimp [MP_9, P_68, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hdom, hbez⟩ := h
  have := hdom
  have := hbez
  have hle : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ hle, IsBezout.of_localization S⟩

end DartLean
