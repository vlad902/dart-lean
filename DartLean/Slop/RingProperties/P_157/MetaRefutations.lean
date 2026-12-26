module

public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.Slop.Rings.R_100258.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Localization.LocalizationUGPParity
public import DartLean.Slop.RingTheorems.T_472
public import DartLean.Slop.NCAdicCompletion.DedekindFinite
public import DartLean.Slop.Rings.R_100238.Def
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_157`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000157` (UGP) is **not** inherited by localizations (`METAPROP_000009`): the local
(hence UGP) ring `R = (ℚ[x,u,v]/(xu))_{(x,u,v)}` has the non-UGP localization `R[1/(x² − v² + u)]`,
where `x` and `x(x − v)` generate the same ideal but are not unit multiples (a parity clash of
`v`-adic orders along the line `x = u = 0`).  See `DartLean/Slop/Localization/LocalizationUGPParity.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_157.{u} : ¬ MP_9.{u} P_157 :=
  LocUGPParity.localizationOf.not_MP_9 (P_157.ulift_iff.mpr LocUGPParity.P_157_left_R)
    (fun h => LocUGPParity.not_P_157_left_T (P_157.ulift_iff.mp h))

/-- **`MP_11` (local property) — REFUTED.**  DART-unrecorded.  Every local ring is UGP
(`LocUGPParity.P_157_of_isLocalRing`), so every stalk of any commutative ring is UGP; the
commutative ring `LocUGPParity.T = R[1/s]` of `not_MP_9_P_157` is not UGP
(`LocUGPParity.not_P_157_left_T`), so it has all stalks UGP without being UGP. -/
@[dart_metaproperty]
theorem not_MP_11_P_157.{u} : ¬ MP_11.{u} P_157 := by
  intro h
  have hT : ¬ P_157.left (ULift.{u} LocUGPParity.T) :=
    fun h' => LocUGPParity.not_P_157_left_T (P_157.ulift_iff.mp h')
  have : Nontrivial (ULift.{u} LocUGPParity.T) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hT fun a b _ => ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  exact hT (h fun 𝔭 _ => LocUGPParity.P_157_of_isLocalRing)

/-- **`MP_13` (`I`-adic completion) — REFUTED.**  Left UGP forces Dedekind-finiteness (`T_471`: UGP
⇒ IC, `T_472`: IC ⇒ DF; directly, `a b = 1` gives `R b = R = R 1`, so `b = u 1` is a unit), and the
domain `ℚ⟨x,y⟩ = R_165` is UGP (`P_157_left_R_165`), so `not_MP_13_of_imp_P_41` applies: the
completion of `R_165` at `ker (R_165 ↠ R_119)` maps onto the non-DF `R_119` with kernel in `J`. -/
@[dart_metaproperty]
theorem not_MP_13_P_157.{u} : ¬ MP_13.{u} P_157 :=
  not_MP_13_of_imp_P_41 (fun _ _ h ↦ T_472 (T_471 h)) (P_157.ulift_iff.mpr P_157_left_R_165)

/-- **`MP_10` (centre) — REFUTED.**  DART-unrecorded.  Witness
`T = [[ℤ/25, ℤ/5], [0, ℤ]]` (`DartLean/Slop/Rings/R_100238/Def.lean`): `T` is left UGP
(`P_157_left_R_100238`), while its centre `R_100239 ≅ ℤ/25 ×_{𝔽₅} ℤ` is not: `[[5, 0], [0, 0]]` and
`[[10, 0], [0, 0]]` generate the same ideal, but a central unit has `ℤ`-corner `±1 ≢ 2 mod 5`
(`not_P_157_left_R_100239`). -/
@[dart_metaproperty]
theorem not_MP_10_P_157.{u} : ¬ MP_10.{u} P_157 := fun h =>
  not_P_157_left_R_100239
    (P157.of_ringEquiv (Subring.centerCongr ULift.ringEquiv)
      (h (P_157.ulift_iff.mpr P_157_left_R_100238)))

/-- `PROP_000157` does not satisfy `METAPROP_000014` (power series rings).  DART-unrecorded.  A
negative answer to D. D. Anderson, M. Axtell, S. J. Forman & J. Stickles, *When are associates unit
multiples?*, Rocky Mountain J. Math. **34** (2004) 811–828, Question 21: the pullback
`W = ℤ ×_{𝔽₅} {eventually constant 𝔽₅-sequences}` is UGP but `W⟦X⟧` is not
(`DartLean/Slop/Rings/R_100258/Def.lean`). -/
@[dart_metaproperty]
theorem not_MP_14_P_157.{u} : ¬ MP_14.{u} P_157 :=
  PowerSeriesOf.not_MP_14.{0, u}
    (⟨RingEquiv.refl _⟩ : PowerSeriesOf (PowerSeries R_100258.W) R_100258.W)
    (P_157.ulift_iff.mpr R_100258.P_157_W)
    (fun h => R_100258.not_P_157_powerSeries_W (P_157.ulift_iff.mp h))

end DartLean
