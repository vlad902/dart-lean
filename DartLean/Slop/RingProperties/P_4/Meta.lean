module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_4.Def
public import Mathlib.RingTheory.SimpleRing.Field
public import DartLean.Slop.Matrix.CornerSimple
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Radicals.JacobsonQuotient
public import Mathlib.RingTheory.SimpleRing.Matrix

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_4` ("simple Artinian")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000004`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000004`).

The center of a simple ring is a field (`IsSimpleRing.isField_center`, the classical fact behind
central simple algebra theory), and a field is both simple (`isSimpleRing_iff_isField`) and
Artinian (`DivisionRing.instIsArtinianRing`).  Only simplicity of `R` is used; the Artinian
hypothesis is not needed. -/
@[dart_metaproperty]
theorem MP_10_P_4 : MP_10 P_4 := by
  dsimp [MP_10, P_4, RingProperty.left]
  rintro R _ ⟨hsimp, -⟩
  have := hsimp
  have hf : IsField (Subring.center R) := IsSimpleRing.isField_center R
  refine ⟨(isSimpleRing_iff_isField _).mpr hf, ?_⟩
  let _ := hf.toField
  infer_instance

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000004`).

Both halves transfer to a *nonzero* corner: simplicity by the pullback-ideal argument
`Corner.isSimpleRing` (`DartLean/Slop/Matrix/CornerSimple.lean`), Artinianness by `Corner.isArtinianRing`
(`DartLean/Slop/Matrix/Corner.lean`).

Fullness is used only to know `e ≠ 0` (`ne_zero_of_full`), and that is exactly what `MP_7` lacks:
at `e = 0` the corner is the zero ring, which is Artinian but not simple, so **`MP_7` is false for
`PROP_000004`** while `MP_8` holds. -/
@[dart_metaproperty]
theorem MP_8_P_4 : MP_8 P_4 := by
  dsimp [MP_8, P_4, RingProperty.left]
  intro R _ e he hfull h
  obtain ⟨hsimple, hart⟩ := h
  have := hsimple
  have := hart
  exact ⟨Corner.isSimpleRing he (ne_zero_of_full hfull), Corner.isArtinianRing he⟩

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000004`).

Same degenerate route as `MP_9_P_3`: `P_4 = IsSimpleRing ∧ IsArtinianRing`, and on a commutative
ring the first conjunct alone already forces `IsField` (`isSimpleRing_iff_isField`), so a
localization with `Nontrivial (Localization S)` is `R` itself and both conjuncts transport along
`IsLocalization.atUnits`. -/
@[dart_metaproperty]
theorem MP_9_P_4 : MP_9 P_4 := by
  dsimp [MP_9, RingProperty.left]
  intro R _ S _ h
  have hfield : IsField R := (isSimpleRing_iff_isField R).mp h.1
  exact P_4.well_defined
    (IsLocalization.atUnits R S (S := Localization S)
      (le_isUnit_submonoid_of_isField hfield S)).toRingEquiv h

/-! ### Matrix rings (`MP_2`) and Morita invariance (`MP_1`) -/

/-- **Matrix rings** (`MP_2`).  DART-unrecorded (`METAPROP_000002` has no record for
`PROP_000004`).

Both conjuncts are already Mathlib instances, one per half of Wedderburn's setting:
`IsSimpleRing.matrix` (`Mathlib/RingTheory/SimpleRing/Matrix.lean`, which is exactly the
order isomorphism `TwoSidedIdeal.orderIsoMatrix` transporting `IsSimpleOrder`) and the
`IsArtinianRing (Matrix n n R)` instance of `Mathlib/RingTheory/Artinian/Module.lean`
(`Mₙ(R)` is a finite `R`-module, so `IsArtinianRing.of_finite` applies).  `0 < n` supplies the
`Nonempty (Fin n)` that simplicity needs — over the empty index the matrix ring is the zero ring,
which is Artinian but not simple.

Classically this is one direction of the statement that simple Artinian is a Morita-invariant
class (Lam, *A First Course in Noncommutative Rings*, GTM 131, §3 and Thm 18.33). -/
@[dart_metaproperty]
theorem MP_2_P_4 : MP_2 P_4 := by
  dsimp [MP_2, P_4, RingProperty.left]
  rintro R _ n hn ⟨hsimple, hart⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := hsimple
  have := hart
  exact ⟨inferInstance, inferInstance⟩

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000004`).

Free from `MP_2_P_4` and `MP_8_P_4` via the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is isomorphic to a *full* corner of
some `Mₙ(R)`.  This recovers the classical Wedderburn–Artin statement that the simple Artinian
rings form a Morita-invariant class. -/
@[dart_metaproperty]
theorem MP_1_P_4 : MP_1 P_4 := MP_1_of_MP_2_and_MP_8 MP_2_P_4 MP_8_P_4

/-! ### Quotient rings (`MP_4`) -/

/-- **Quotients.**  DART-unrecorded (`METAPROP_000004` has no record for `PROP_000004`).

Degenerate, and true for the strongest possible reason: a simple ring has **no** proper nonzero
two-sided ideal, so the only quotient `MP_4` ever forms is (a copy of) `R` itself.  The proof does
not even need to say so: `I.ringCon.mk'` is surjective, hence the quotient is Artinian
(`Function.Surjective.isArtinianRing`), and it is nonzero because `I ≠ ⊤`, hence simple by
`JacobsonQuotient.isSimpleRing_of_surjective` (a nonzero surjective image of a simple ring is
simple — the kernel is `⊥` or `⊤`, and `⊤` would force `1 = 0` downstairs).

Note that unlike most `MP_4` proofs the hypothesis `I ≠ ⊤` is genuinely used:
the zero ring is Artinian but not simple (`IsSimpleRing` requires `Nontrivial`). -/
@[dart_metaproperty]
theorem MP_4_P_4 : MP_4 P_4 := by
  dsimp [MP_4, P_4, RingProperty.left]
  rintro R _ I hI ⟨hsimple, hart⟩
  have : IsSimpleRing R := hsimple
  have : IsArtinianRing R := hart
  have hnt : Nontrivial I.ringCon.Quotient := by
    refine ⟨I.ringCon.mk' 1, I.ringCon.mk' 0, fun hcon => hI ?_⟩
    have hrel : I.ringCon 1 0 := (RingCon.eq I.ringCon).mp hcon
    rw [TwoSidedIdeal.rel_iff, sub_zero] at hrel
    exact (TwoSidedIdeal.one_mem_iff I).mp hrel
  exact ⟨JacobsonQuotient.isSimpleRing_of_surjective I.ringCon.mk' I.ringCon.mk'_surjective,
    I.ringCon.mk'_surjective.isArtinianRing⟩

/-! ### `MP_13` (adic completion) is **TRUE** for `P_4` -/

/-- **`MP_13` is TRUE for `P_4` (simple Artinian).**  DART-unrecorded.  The only proper two-sided
ideal of a simple ring is `⊥` (`eq_bot_of_isSimpleRing`), which is idempotent, so the completion
is `R ⧸ ⊥ ≅ R` (`MP_13_of_MP_4_of_mul_self`, with `MP_4_P_4`). -/
@[dart_metaproperty]
theorem MP_13_P_4 : MP_13 P_4 :=
  DartLean.MP_13_of_MP_4_of_mul_self MP_4_P_4 fun {A} _ hA I _ hI => by
    have : IsSimpleRing A := hA.1
    rw [eq_bot_of_isSimpleRing I hI, Submodule.mul_bot]

end DartLean
