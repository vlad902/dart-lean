module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.Radicals.JacobsonQuotient
public import DartLean.Slop.Matrix.CornerSimple
public import DartLean.Slop.RingProperties.P_24.Center
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.PowerSeries.PowerSeriesRegular
public import DartLean.Slop.Matrix.Morita

@[expose] public section

universe u

namespace DartLean

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000029`).

`eRe ⧸ J(eRe) ≃+* ē (R ⧸ J(R)) ē` for any idempotent (`Corner.quotJacobsonEquiv`,
`DartLean/Slop/Radicals/JacobsonIdempotent.lean`), and a *nonzero* corner of a simple ring is simple
(`Corner.isSimpleRing`, `DartLean/Slop/Matrix/CornerSimple.lean`).  The image `ē` is nonzero because an
idempotent lying in `J(R)` is `0` (`eq_zero_of_isIdempotentElem_of_mem_jacobson`) while `e ≠ 0`
by fullness (`ne_zero_of_full`).

As for `PROP_000004`, fullness is used only to rule out `e = 0`; the zero ring is not simple, so
**`MP_7` is false for `PROP_000029`**. -/
@[dart_metaproperty]
theorem MP_8_P_29 : MP_8 P_29 := by
  dsimp [MP_8, P_29, RingProperty.left]
  intro R _ e he hfull h
  have := h
  have hntR : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with _ | hn
    · exact absurd (Function.Surjective.subsingleton
        (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)))
        (not_subsingleton (R ⧸ Ring.jacobson R))
    · exact hn
  have he0 : e ≠ 0 := ne_zero_of_full hfull
  have hbar : (Ideal.Quotient.mk (Ring.jacobson R) e) ≠ 0 := by
    intro hc
    exact he0 (eq_zero_of_isIdempotentElem_of_mem_jacobson he
      (Ideal.Quotient.eq_zero_iff_mem.1 hc))
  have hsc : IsSimpleRing (he.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner :=
    Corner.isSimpleRing (he.map (Ideal.Quotient.mk (Ring.jacobson R))) hbar
  exact IsSimpleRing.of_ringEquiv (Corner.quotJacobsonEquiv he).symm hsc

/-! ### The centre (`MP_10`) -/

/-- **The centre of a "top simple" ring is top simple.**  DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000029`).

`Z(R)` is in fact **local**, with maximal ideal `Z(R) ∩ J(R)`
(`Center.isLocalRing_center_of_isSimpleRing_quotient`, `DartLean/Slop/RingProperties/P_24/
Center.lean`): a central element outside `J(R)` maps to a nonzero element of the *field*
`Z(R ⧸ J(R))` (`IsSimpleRing.isField_center`), so it is invertible mod `J(R)`, hence invertible in
`R`, hence — its inverse being central again — invertible in `Z(R)`; and a central element inside
`J(R)` is a non-unit.  So `Z(R) ⧸ J(Z(R))` is a field, in particular simple.

This generalizes the repo's `MP_10_P_23` ("the centre of a local ring is local"), which is the
case `J(R)` maximal. -/
@[dart_metaproperty]
theorem MP_10_P_29 : MP_10 P_29 := by
  dsimp [MP_10, P_29, RingProperty.left]
  intro R _ h
  have hloc := Center.isLocalRing_center_of_isSimpleRing_quotient h
  have e := Center.quotJacobsonEquivResidue (Subring.center R)
  exact IsSimpleRing.of_ringEquiv e.symm inferInstance

/-! ### Matrix rings and Morita invariance (`MP_2`/`MP_1`) — both **TRUE** -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000029`).

`Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))` (`matrixQuotJacobsonEquiv`,
`DartLean/Slop/Radicals/MatrixJacobson.lean`, from `J(Mₙ(R)) = Mₙ(J(R))`), and a matrix ring over a simple
ring is simple (`IsSimpleRing.matrix`, Mathlib, via the order isomorphism
`TwoSidedIdeal R ≃o TwoSidedIdeal (Mₙ(R))`).  Simplicity then transports back along the equivalence
(`IsSimpleRing.of_ringEquiv`).  `n > 0` is needed only to supply `Nonempty (Fin n)`. -/
@[dart_metaproperty]
theorem MP_2_P_29 : MP_2 P_29 := by
  dsimp [MP_2, P_29, RingProperty.left]
  intro R _ n hn h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := h
  exact IsSimpleRing.of_ringEquiv (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm inferInstance

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000029`).

Free from `MP_2_P_29` and `MP_8_P_29` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_1_P_29 : MP_1 P_29 := MP_1_of_MP_2_and_MP_8 MP_2_P_29 MP_8_P_29

/-! ### Quotient rings (`MP_4`) — **TRUE**

DART-unrecorded (`METAPROP_000004` has no record for `PROP_000029`).

The whole column `P_29`/`P_30`/`P_31` (and `P_82`) rests on one hypothesis-free observation, which
is separate from the `JacobsonQuotient` toolkit because it needs **no**
semisimplicity assumption on `R ⧸ J(R)`:

> for any **surjective** `f : R →+* S`, the "top" `S ⧸ J(S)` is a surjective image of the top
> `R ⧸ J(R)`.

Indeed `f (J(R)) ⊆ J(S)` always (`Ring.le_comap_jacobson`), so `R → S → S ⧸ J(S)` kills `J(R)` and
factors through `R ⧸ J(R)`; the factorisation is surjective because the composite is.  (The
toolkit's `jacobson_eq_map` computes `J(S)` *exactly* and needs `R ⧸ J(R)` semisimple; here we only
ever need the one-sided inclusion, which is free.  This is why `P_29`'s `MP_4` holds even though
a simple ring need not be semisimple — e.g. the Weyl algebra.)

So `MP_4` for `P_29` is: a **nonzero** surjective image of a simple ring is simple
(`JacobsonQuotient.isSimpleRing_of_surjective`), and `S ⧸ J(S)` is nonzero because `S = R ⧸ I` is
nontrivial (`I ≠ ⊤`) and `J(S) < ⊤` (`Ring.jacobson_lt_top`).  `MP_4`'s properness hypothesis is
therefore genuinely used, exactly as in `MP_4_P_28`.

Equivalently, and more conceptually: `R ⧸ J(R)` simple says `J(R)` is a *maximal* two-sided ideal,
and no proper two-sided ideal `I` can escape `J(R)` (`I + J(R) = R` would give `1 = i + j` with
`i = 1 - j` a unit), so every proper `I` satisfies `I ≤ J(R)` and `S ⧸ J(S) ≅ R ⧸ J(R)` on the
nose.  The surjection argument below avoids having to prove that. -/

/-- The induced surjection `R ⧸ J(R) ↠ S ⧸ J(S)` along a surjective ring hom `f : R →+* S`.
Hypothesis-free (contrast `JacobsonQuotient.quotJacobsonMap`, which lands in `S ⧸ f(J(R))`). -/
def quotJacobsonTopHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S) [RingHomSurjective f] :
    R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ring.jacobson S)).comp f) fun a ha => by
    simpa [Ideal.Quotient.eq_zero_iff_mem] using Ring.le_comap_jacobson f ha

theorem quotJacobsonTopHom_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    [RingHomSurjective f] : Function.Surjective (quotJacobsonTopHom f) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _
    (Ideal.Quotient.mk_surjective.comp RingHomSurjective.is_surjective)

/-- The quotient of a two-sided ideal `I ≠ ⊤` is a nontrivial ring. -/
theorem nontrivial_ringCon_quotient {R : Type*} [Ring R] (I : TwoSidedIdeal R) (hI : I ≠ ⊤) :
    Nontrivial I.ringCon.Quotient := by
  refine ⟨I.ringCon.mk' 1, I.ringCon.mk' 0, fun h => hI ?_⟩
  have hrel : I.ringCon 1 0 := (RingCon.eq I.ringCon).mp h
  rw [TwoSidedIdeal.rel_iff, sub_zero] at hrel
  exact (TwoSidedIdeal.one_mem_iff I).mp hrel

/-- **A nonzero surjective image of a "top simple" ring is "top simple".** -/
theorem isSimpleRing_quotJacobson_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    [RingHomSurjective f] [Nontrivial S] (h : IsSimpleRing (R ⧸ Ring.jacobson R)) :
    IsSimpleRing (S ⧸ Ring.jacobson S) := by
  have hnt : Nontrivial (S ⧸ Ring.jacobson S) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top S).ne
  exact JacobsonQuotient.isSimpleRing_of_surjective _ (quotJacobsonTopHom_surjective f)

/-- **Quotient rings** (`MP_4`).  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000029`).  See the section docstring above. -/
@[dart_metaproperty]
theorem MP_4_P_29 : MP_4 P_29 := by
  dsimp [MP_4, P_29, RingProperty.left]
  intro R _ I hI h
  have : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  have : Nontrivial I.ringCon.Quotient := nontrivial_ringCon_quotient I hI
  exact isSimpleRing_quotJacobson_of_surjective I.ringCon.mk' h

/-! ### Power series rings (`MP_14`) -/

/-- **`R⟦X⟧` is top simple whenever `R` is.**  DART-unrecorded (`METAPROP_000014` has no record
for `PROP_000029`).

`P_29` is a condition *purely on `R ⧸ J(R)`*, and
`powerSeriesQuotJacobsonEquiv : R⟦X⟧ ⧸ J(R⟦X⟧) ≃+* R ⧸ J(R)`
(`DartLean/Slop/PowerSeries/PowerSeriesRegular.lean`, built on `mem_jacobson_powerSeries_iff`:
`f ∈ J(R⟦X⟧) ↔ constantCoeff f ∈ J(R)`) identifies the two tops.  So the whole content is a
transport of `IsSimpleRing` along a ring isomorphism.

This is the `MP_14` bulk rule of the column ("any property expressible as a condition on
`R ⧸ J(R)` is `MP_14`-free"), the same mechanism that gives `MP_14_P_23`/`MP_14_P_24`/
`MP_14_P_25`.  Contrast the polynomial column, where DART records `MP_12` **false** for
`PROP_000029`: `J(R[X])` is nil (Amitsur), so `R[X] ⧸ J(R[X])` is far larger than `R ⧸ J(R)` and
is never simple. -/
@[dart_metaproperty]
theorem MP_14_P_29 : MP_14 P_29 := by
  dsimp [MP_14, P_29, RingProperty.left]
  intro R _ hR
  exact IsSimpleRing.of_ringEquiv (powerSeriesQuotJacobsonEquiv (R := R)).symm hR

/-! ### `MP_13` (adic completion) is **TRUE** for `P_29` -/

/-- **`MP_13` is TRUE for `P_29` (top simple).**  DART-unrecorded.  `R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸
J(R ⧸ I)` (`NCAdicCompletion.quotJacobsonEquiv`), and `R ⧸ I` is top simple (`MP_4_P_29`). -/
@[dart_metaproperty]
theorem MP_13_P_29 : MP_13 P_29 := by
  intro R _ I _ hI hR
  have h : IsSimpleRing ((R ⧸ I) ⧸ Ring.jacobson (R ⧸ I)) :=
    NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_29 I hI hR
  exact IsSimpleRing.of_ringEquiv (NCAdicCompletion.quotJacobsonEquiv I).symm h

end DartLean
