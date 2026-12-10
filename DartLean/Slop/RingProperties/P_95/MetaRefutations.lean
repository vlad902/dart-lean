module

public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_100008.NakayamaCycleWitness
public import DartLean.Slop.Rings.R_217.Properties
public import DartLean.Slop.Idealization.BjorkMatrixPInjective
public import DartLean.Slop.Polynomial.ShiftField
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist
public import DartLean.Slop.Idealization.LocalizationMatlisIdealization

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_95` -/

namespace DartLean

/-- `PROP_000095` (principally injective) is **not** preserved by corner rings `eRe` (`METAPROP_000007`, no
fullness): `A = 𝔽₂Q/rad²` for the cyclic quiver `1 → 2 → 3 → 1` is quasi-Frobenius, hence has
`P_95` (`NakayamaCycle.P_95_left_nakA`), while its corner at the non-full idempotent
`e = e₁ + e₂` is `T₂(𝔽₂) = R_217` (`R_217_cornerOf_nakA`), which does not
(`not_P_95_left_R_217`). -/
@[dart_metaproperty]
theorem not_MP_7_P_95.{u} : ¬ MP_7.{u} P_95 :=
  R_217_cornerOf_nakA.not_MP_7 (P_95.ulift_iff.mpr NakayamaCycle.P_95_left_nakA)
    (fun h => not_P_95_left_R_217 (P_95.ulift_iff.mp h))

/-- `PROP_000095` does not pass to localizations (`METAPROP_000009`). DART-unrecorded.
Witness: the Nagata idealization `R = ℚ⟦x⟧⟦y⟧ ⋉ E(ℚ)` of the injective hull of the residue field
(`DartLean/Slop/Idealization/LocalizationMatlisIdealization.lean`) is self-injective with a minimum nonzero
ideal, hence pseudo-Frobenius, while `R[1/(x, 0)] ≅ ℚ⟦x⟧⟦y⟧[1/x]` is a domain that is not a
field. -/
@[dart_metaproperty]
theorem not_MP_9_P_95.{u} : ¬ MP_9.{u} P_95 :=
  (LocMatlis.localizationOf (K := ℚ)).not_MP_9 (P_95.ulift_iff.mpr LocMatlis.P_95_MR)
    (fun h => LocMatlis.not_P_95_TL (P_95.ulift_iff.mp h))

/-! ## Power series rings (`MP_14`) — **REFUTED**

**DART-unrecorded** (`METAPROP_000014` has no record for `PROP_000095`).

**Witness**: `F2Witness = ULift (ZMod 2)`, a field, hence semisimple, hence self-injective and a
fortiori principally injective (`pInjective_of_injective`).  `F2Witness⟦X⟧` is *not* principally
injective, and neither is `R⟦X⟧` for **any** nontrivial ring `R`.

**Reason** (`not_P_95_powerSeries`, `DartLean/Slop/PowerSeries/PowerSeriesInjective.lean`): by the annihilator
criterion `P_95_iff` (Nicholson-Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts 158 (2003),
Lemma 5.1, p. 96, mirrored to the left-handed convention), left P-injectivity says `r(l a) = aR`
for every `a`.  Take `a = X`: right multiplication by `X` on `R⟦X⟧` is injective, so `l(X) = 0`
and `r(l X) = R⟦X⟧`, whereas `X · R⟦X⟧` consists only of series with zero constant coefficient.
Equivalently, the map `R⟦X⟧ · X → R⟦X⟧`, `g * X ↦ g`, does not extend to `R⟦X⟧` — extending it
would make `X` a unit.

DART records `MP_12` false for `PROP_000095`; the power-series column fails for the *same*
elementary reason, with no witness search needed. -/

end DartLean
