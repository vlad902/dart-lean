module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingProperties.P_29.Meta

@[expose] public section

universe u

namespace DartLean

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000030`).

`P_30` is `P_29` (top simple) plus `P_24` (`R ⧸ J(R)` Artinian).  The first half is `MP_8_P_29`'s
argument, the second is the already-formalized `MP_7_P_24`.  Fullness is used only for the
simplicity half (to rule out `e = 0`), so **`MP_7` is false for `PROP_000030`** as well. -/
@[dart_metaproperty]
theorem MP_8_P_30 : MP_8 P_30 := by
  dsimp [MP_8, P_30, RingProperty.left]
  intro R _ e he hfull h
  obtain ⟨h29, h24⟩ := h
  have := h29
  refine ⟨?_, MP_7_P_24 he h24⟩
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

/-- **The centre of a "top simple Artinian" ring is top simple Artinian.**  DART-unrecorded
(`METAPROP_000010` has no record for `PROP_000030`).

Only the *simplicity* conjunct of the hypothesis is used: by `MP_10_P_29` the quotient
`Z(R) ⧸ J(Z(R))` is already a **field**, which is both simple and Artinian.  (So the Artinian
conjunct of `P_30` comes for free on the centre — the sharper true statement is
"`R ⧸ J(R)` simple ⟹ `Z(R) ⧸ J(Z(R))` is a field".) -/
@[dart_metaproperty]
theorem MP_10_P_30 : MP_10 P_30 := by
  dsimp [MP_10, P_30, RingProperty.left]
  intro R _ h
  have hloc := Center.isLocalRing_center_of_isSimpleRing_quotient h.1
  have e := Center.quotJacobsonEquivResidue (Subring.center R)
  exact ⟨IsSimpleRing.of_ringEquiv e.symm inferInstance, e.symm.isArtinianRing⟩

/-! ### Matrix rings and Morita invariance (`MP_2`/`MP_1`) — both **TRUE** -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000030`).

Both conjuncts pass through the single equivalence `Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))`
(`matrixQuotJacobsonEquiv`, `DartLean/Slop/Radicals/MatrixJacobson.lean`):

* simplicity is `MP_2_P_29`'s argument (`IsSimpleRing.matrix`);
* Artinian-ness is Mathlib's `IsArtinianRing (Matrix n n S)` instance for `S` Artinian (`Mₙ(S)` is
  a finite `S`-module, `IsArtinianRing.of_finite`), transported by `RingEquiv.isArtinianRing`.

This is the matrix half of the classical statement that "semisimple Artinian mod the radical" is a
Morita-invariant condition (Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM **131**,
§21, and Anderson–Fuller §22). -/
@[dart_metaproperty]
theorem MP_2_P_30 : MP_2 P_30 := by
  dsimp [MP_2, P_30, RingProperty.left]
  intro R _ n hn h
  obtain ⟨hsimple, hart⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := hsimple
  have := hart
  refine ⟨IsSimpleRing.of_ringEquiv (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm
    inferInstance, ?_⟩
  exact RingEquiv.isArtinianRing (R := Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R))
    (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000030`).

Free from `MP_2_P_30` and `MP_8_P_30` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`. -/
@[dart_metaproperty]
theorem MP_1_P_30 : MP_1 P_30 := MP_1_of_MP_2_and_MP_8 MP_2_P_30 MP_8_P_30

/-- **Quotient rings** (`MP_4`) — **TRUE**.  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000030`).

`P_30` is by definition the conjunction of `P_29` ("top simple") and `P_24` ("semilocal"), and both
conjuncts pass to proper quotients:

* the simple half is `MP_4_P_29` (a nonzero surjective image of a simple ring is simple, applied to
  the induced surjection `R ⧸ J(R) ↠ S ⧸ J(S)` — see the section docstring in `P_29/Meta.lean`);
* the Artinian half is `MP_4_P_24` (`R ⧸ J(R)` Artinian is semisimple, so
  `JacobsonQuotient.jacobson_eq_map` applies and `S ⧸ J(S)` is a surjective image of a semisimple
  ring).

Classically this is the statement that a proper quotient of a semilocal ring with simple top is
again such; equivalently, `J(R)` being a maximal two-sided ideal forces every proper two-sided
`I ≤ J(R)`, whence `S ⧸ J(S) ≅ R ⧸ J(R)` on the nose. -/
@[dart_metaproperty]
theorem MP_4_P_30 : MP_4 P_30 := by
  dsimp [MP_4, P_30, RingProperty.left]
  intro R _ I hI h
  exact ⟨MP_4_P_29 I hI h.1, MP_4_P_24 I hI h.2⟩

/-! ### Power series rings (`MP_14`) -/

/-- **`R⟦X⟧` is top simple Artinian whenever `R` is.**  DART-unrecorded (`METAPROP_000014` has no
record for `PROP_000030`).

Both conjuncts of `P_30` are conditions on `R ⧸ J(R)` alone, so this is `MP_14_P_29` and
`MP_14_P_24` side by side, transported along
`powerSeriesQuotJacobsonEquiv : R⟦X⟧ ⧸ J(R⟦X⟧) ≃+* R ⧸ J(R)`.  Note that the ring `R⟦X⟧` itself
is *never* Artinian (the chain `(X) ⊋ (X²) ⊋ ⋯`), so the Artinian conjunct really does have to be
read on the top — which is exactly how `P_30` is stated. -/
@[dart_metaproperty]
theorem MP_14_P_30 : MP_14 P_30 := by
  dsimp [MP_14, P_30, RingProperty.left]
  intro R _ hR
  exact ⟨MP_14_P_29 hR.1, MP_14_P_24 hR.2⟩

/-! ### `MP_13` (adic completion) is **TRUE** for `P_30` -/

/-- **`MP_13` is TRUE for `P_30` (top simple Artinian).**  DART-unrecorded.  `R̂ ⧸ J(R̂) ≃+*
(R ⧸ I) ⧸ J(R ⧸ I)` (`NCAdicCompletion.quotJacobsonEquiv`), and `R ⧸ I` has the property
(`MP_4_P_30`). -/
@[dart_metaproperty]
theorem MP_13_P_30 : MP_13 P_30 := by
  intro R _ I _ hI hR
  obtain ⟨h1, h2⟩ := NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_30 I hI hR
  exact ⟨IsSimpleRing.of_ringEquiv (NCAdicCompletion.quotJacobsonEquiv I).symm h1,
    (NCAdicCompletion.quotJacobsonEquiv I).symm.isArtinianRing⟩

end DartLean
