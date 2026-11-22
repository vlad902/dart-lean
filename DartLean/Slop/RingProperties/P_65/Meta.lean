module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

universe u

namespace DartLean

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000065`).

`P_65` is `IsDomain R ∧ IsPrincipalIdealRing R`, and a domain has no idempotents besides `0` and `1` (`x * (x - 1) = 0` and no zero
divisors).  A *full* idempotent cannot be `0` (that would force `1 ∈ ⊥`), so `e = 1` and the corner
`eRe` is `R` itself.  See `DartLean.MP_8_of_isDomain`.

Note the fullness hypothesis is genuinely doing work here: without it `e = 0` is legal and `0R0` is
the zero ring, which is not a domain — so the corresponding `MP_7` statement is **false** for this
property. -/
@[dart_metaproperty]
theorem MP_8_P_65 : MP_8 P_65 := MP_8_of_isDomain P_65 fun h ↦ h.1

theorem P_65_qWitness : P_65.left QWitness.{u} := by dsimp [P_65]; exact ⟨inferInstance, inferInstance⟩

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000065`).

`P_65 = IsDomain ∧ IsPrincipalIdealRing`, and both halves localize: the domain half is the
`MP_9_P_8` route (`le_nonZeroDivisors_of_nontrivial_localization` +
`IsLocalization.isDomain_of_le_nonZeroDivisors`, where `Nontrivial (Localization S)` is
load-bearing), and principality is the extended-ideal bridge
`isPrincipalIdealRing_localization`.  Classical: a localization of a PID is a PID.
Atiyah–Macdonald, Ch. 3; Kaplansky, *Commutative Rings*, §I.1. -/
@[dart_metaproperty]
theorem MP_9_P_65 : MP_9 P_65 := by
  dsimp [MP_9, P_65, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hdom, hpid⟩ := h
  have := hdom
  refine ⟨?_, isPrincipalIdealRing_localization S hpid⟩
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (le_nonZeroDivisors_of_nontrivial_localization S)

end DartLean
