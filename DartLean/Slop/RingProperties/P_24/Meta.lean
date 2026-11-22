module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.RingProperties.P_24.Center
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Products.PiIdealLattice
public import DartLean.Slop.Radicals.JacobsonQuotient
public import DartLean.Slop.PowerSeries.PowerSeriesRegular

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_24` (semilocal rings: `IsArtinianRing (R ⧸ Ring.jacobson R)`)

DART records `MP_1` (Morita invariance), `MP_2` (matrix rings) and `MP_8` (full-idempotent
corners). `MP_2` is proved *directly* (see `MP_2_P_24`, via `J(Mₙ(R)) = Mₙ(J(R))`), and `MP_1` is
then free from `MP_2` + `MP_8` through `DartLean.Morita`'s `MP_1_of_MP_2_and_MP_8`. `MP_8` is proved
here
in the stronger, unconditional form `MP_7` (the corner `eRe` for an *arbitrary* idempotent `e`, full
or not), with `MP_8` following for free via the generic `MP_8_of_MP_7` bridge.

## `MP_7_P_24` / `MP_8_P_24`

The route avoids ever computing `Ring.jacobson idem.Corner` directly:

1. `R ⧸ Ring.jacobson R` is Artinian (the hypothesis) and has trivial Jacobson radical
   (`Ring.jacobson_quotient_jacobson`), so it is semisimple
   (`IsArtinianRing.isSemisimpleRing_iff_jacobson`, the same step `P_24`'s own `symmetric` proof in
   `Def.lean` already takes).
2. The corner of a semisimple ring at *any* idempotent is semisimple, unconditionally
   (`Corner.isSemisimpleRing`, `DartLean/Slop/Matrix/Corner.lean` — pulled out of `P_5`'s `MP_7_P_5`
   argument, which never actually used `P_5` beyond `IsSemisimpleRing`). Applied to the image
   idempotent `ē := π e` of `R ⧸ Ring.jacobson R`, this gives `ē (R ⧸ J(R)) ē` semisimple.
2. `eRe ⧸ Ring.jacobson eRe ≃+* ē (R ⧸ J(R)) ē` (`Corner.quotJacobsonEquiv`,
   `DartLean/Slop/Radicals/JacobsonIdempotent.lean`), again for *any* idempotent — new infrastructure
   completing Lam's corner-Jacobson equality `J(eRe) = e J(R) e` (`(21.10)`) to a
   full ring isomorphism, via the first isomorphism theorem applied to the surjective corner hom
   `Corner.quotHom`. Transporting semisimplicity across it and then using the standard
   `IsSemisimpleRing → IsArtinianRing` instance finishes.

DART only records the full-idempotent case (`METAPROP_000008`); this file proves the strictly
stronger unconditional `MP_7`, matching the pattern already used for `P_64` (Noetherian, via
`Corner.toIdealOrderEmbedding`) and `P_5`/`P_9` (semisimple/prime corners). -/

/-- **Matrix rings.** Direct, no Morita theory: `R ⧸ J(R)` is Artinian with trivial radical, hence
semisimple; `Mₙ` of a semisimple ring is semisimple (Mathlib's
`Matrix.instIsSemisimpleRing`); and `Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))`
(`matrixQuotJacobsonEquiv`, built on Mathlib's `J(Mₙ(R)) = Mₙ(J(R))`), so `Mₙ(R) ⧸ J(Mₙ(R))` is
semisimple and in particular Artinian. -/
@[dart_metaproperty]
theorem MP_2_P_24 : MP_2 P_24 := by
  dsimp [MP_2, P_24, RingProperty.left]
  intro R _ n _hn hR
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have hquot : IsSemisimpleRing (Matrix (Fin n) (Fin n) R ⧸ Ring.jacobson (Matrix (Fin n) (Fin n) R))
    := (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm.isSemisimpleRing
  infer_instance

/-- **The corner `eRe` for an *arbitrary* idempotent `e`.** See the module docstring: `R ⧸ J(R)`
Artinian ⟹ semisimple ⟹ (any-idempotent corner) `ē (R ⧸ J(R)) ē` semisimple ⟹ (corner-quotient
isomorphism) `eRe ⧸ J(eRe)` semisimple ⟹ Artinian. No fullness hypothesis on `e` is needed. -/
@[dart_metaproperty]
theorem MP_7_P_24 : MP_7 P_24 := by
  dsimp [MP_7, P_24, RingProperty.left]
  intro R _ e idem hR
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have hcorner : IsSemisimpleRing (idem.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner :=
    Corner.isSemisimpleRing (idem.map (Ideal.Quotient.mk (Ring.jacobson R)))
  have hquot : IsSemisimpleRing (idem.Corner ⧸ Ring.jacobson idem.Corner) :=
    (Corner.quotJacobsonEquiv idem).symm.isSemisimpleRing
  infer_instance

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_24` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is not needed. -/
@[dart_metaproperty]
theorem MP_8_P_24 : MP_8 P_24 := MP_8_of_MP_7 MP_7_P_24

/-- **Morita invariance.** Free from `MP_2_P_24`/`MP_8_P_24` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_24 : MP_1 P_24 := MP_1_of_MP_2_and_MP_8 MP_2_P_24 MP_8_P_24

/-! ### The centre (`MP_10`) -/

/-- **The centre of a semilocal ring is semilocal** — Camps–Dicks.  DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000024`).

R. Camps and W. Dicks, *On semilocal rings*, Israel J. Math. **81** (1993) 203–211 (the statement
used here is their "a rationally closed subring of a semilocal ring is semilocal"; see also
U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209–232, Remark 4.8).  The
centre is rationally closed — a central unit of `R` is a unit of `Z(R)` — which is the only
property of it the argument uses.

The Lean proof (`Center.isSemisimpleRing_quotient_jacobson_center`,
`DartLean/Slop/RingProperties/P_24/Center.lean`) does **not** go through Camps–Dicks'
`d`-function characterisation; it is a two-step elementary argument:

* `R ⧸ J(R)` is Artinian with zero radical, hence semisimple, so `C := Z(R ⧸ J(R))` is semisimple
  by the already-formalized `MP_10_P_5` — a finite product of fields, in particular with only
  finitely many maximal ideals.
* Every non-unit of `Z(R)` maps to a non-unit of `C` (rational closedness), hence lands in one of
  those finitely many maximal ideals; so each maximal ideal of `Z(R)` is contained in the union of
  the finitely many *prime* contractions `g⁻¹(𝔫ᵢ)`, and **prime avoidance** puts it inside — hence
  equal to — one of them.  A commutative ring with finitely many maximal ideals has
  `Z ⧸ J(Z) ≅ ∏ Z⧸𝔪ᵢ` by CRT, a finite product of fields: semisimple, and in particular Artinian.

Note the *sharper* statement "`J(Z(R)) = Z(R) ∩ J(R)`" is **not** available here (it is for
`P_28`/`P_29`/`P_30`, where the centre comes out local): a rationally closed subring of a finite
product of fields can have nonzero radical, e.g. `ℤ_(p) ↪ ℚ × 𝔽_p`, `a ↦ (a, a mod p)`. -/
@[dart_metaproperty]
theorem MP_10_P_24 : MP_10 P_24 := by
  dsimp [MP_10, P_24, RingProperty.left]
  intro R _ h
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have := Center.isSemisimpleRing_quotient_jacobson_center hss
  infer_instance

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000024`).

The hinge is `PiIdeal.jacobson_pi` (`DartLean/Slop/Products/PiIdealLattice.lean`): the Jacobson radical of
*any* product is the product of the Jacobson radicals, so
`(∀ i, R i) ⧸ J ≃+* ∀ i, (R i ⧸ J (R i))` with no finiteness assumption
(`PiIdeal.piQuotJacobsonEquiv`).  Finiteness only enters at the last step: a *finite* product of
Artinian rings is Artinian, an infinite one need not be. -/

/-- **Finite products — TRUE.**  `(∏ R i) ⧸ J(∏ R i) ≅ ∏ (R i ⧸ J(R i))` is a finite product of
Artinian rings, hence Artinian. -/
@[dart_metaproperty]
theorem MP_5_P_24 : MP_5.{u} P_24 := by
  dsimp [MP_5, P_24, RingProperty.left]
  intro ι _ _ R _ hR
  have _ : ∀ i, IsArtinianRing (R i ⧸ Ring.jacobson (R i)) := hR
  have _ : IsArtinianRing (∀ i, (R i ⧸ Ring.jacobson (R i))) := inferInstance
  exact PiIdeal.piQuotJacobsonEquiv.symm.isArtinianRing

/-- A field is Artinian, hence so is its quotient by the (trivial) Jacobson radical. -/
theorem P_24_f2Witness : P_24.left F2Witness.{u} :=
  (inferInstance : IsArtinianRing (F2Witness.{u} ⧸ Ring.jacobson F2Witness.{u}))

/-- **Quotient rings** (`MP_4`).  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000024`).

**Semilocal passes to quotients.**  `P_24 R` says `R ⧸ J(R)` is Artinian, equivalently (since that
quotient is semiprimitive, `Ring.jacobson_quotient_jacobson`) *semisimple*.  For a surjection
`f : R ↠ S` semisimplicity of `R ⧸ J(R)` forces `J(S) = f(J(R))` and makes `S ⧸ J(S)` a ring
quotient of `R ⧸ J(R)`, hence semisimple, hence Artinian
(`JacobsonQuotient.isSemisimpleRing_quotient_jacobson`; see that file's module docstring for why
the hypothesis is essential — without it `J(S)` can be strictly larger than `f(J(R))`).

`MP_4`'s hypothesis `I ≠ ⊤` is not needed. -/
@[dart_metaproperty]
theorem MP_4_P_24 : MP_4 P_24 := by
  dsimp [MP_4, P_24, RingProperty.left]
  intro R _ I _ hR
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) := hR
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  have := JacobsonQuotient.isSemisimpleRing_quotient_jacobson I.ringCon.mk'
  infer_instance

/-! ### Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000024`).

`P_24` is *by definition* a condition on the single ring `R ⧸ J(R)`, and
`powerSeriesQuotJacobsonEquiv` (`DartLean/Slop/PowerSeries/PowerSeriesRegular.lean`) says
`R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` for **every** ring `R` — the constant-coefficient map is a surjection
whose kernel `(X)` sits inside `J(R⟦X⟧)` (`mem_jacobson_powerSeries_iff`).  So the whole content
transports along a ring isomorphism, with no hypothesis on `R` at all.

Classically this is the statement that a power series ring over a semilocal ring is semilocal
(Lam, *A First Course in Noncommutative Rings*, 2nd ed., §20 — semilocality depends only on
`R/J(R)`).  Contrast `MP_12 P_24`, which DART records **false**: `J(R[X])` is *nil* (Amitsur), so
`R[X] ⧸ J(R[X])` is not a quotient of `R` and nothing transports. -/
@[dart_metaproperty]
theorem MP_14_P_24 : MP_14 P_24 := by
  dsimp [MP_14, P_24, RingProperty.left]
  intro R _ hR
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := hR
  exact (powerSeriesQuotJacobsonEquiv (R := R)).symm.isArtinianRing

/-! ### `MP_13` (adic completion) is **TRUE** for `P_24` -/

/-- **`MP_13` is TRUE for `P_24` (semilocal).**  DART-unrecorded.  `R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸
J(R ⧸ I)` (`NCAdicCompletion.quotJacobsonEquiv`: the kernel of `R̂ → R ⧸ I` lies in `J(R̂)`),
and `R ⧸ I` is semilocal (`MP_4_P_24`). -/
@[dart_metaproperty]
theorem MP_13_P_24 : MP_13 P_24 := by
  intro R _ I _ hI hR
  have : IsArtinianRing ((R ⧸ I) ⧸ Ring.jacobson (R ⧸ I)) :=
    NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_24 I hI hR
  exact (NCAdicCompletion.quotJacobsonEquiv I).symm.isArtinianRing

end DartLean
