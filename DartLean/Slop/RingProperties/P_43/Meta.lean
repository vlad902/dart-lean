module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Completion.AdicCompletionEngines
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_43` (finite ring)

DART records `PROP_000043` as having the metaproperties Morita invariance (`MP_1`), matrix
stability (`MP_2`), subrings (`MP_3`), quotients (`MP_4`), finite products (`MP_5`), the full
corner `eRe` (`MP_8`), localizations (`MP_9`), and the center (`MP_10`); it records `MP_6`
(arbitrary products), `MP_12` (polynomial rings) and `MP_14` (power series) as *not* held, which
is expected: an infinite product/polynomial ring/power series ring over a nonzero finite ring is
infinite. `MP_2`, `MP_3`, `MP_4`, `MP_5`, `MP_9` are all proved directly here — "finite ring"
transfers along matrices/subrings/quotients/finite products/localizations via ordinary
`Finite`-instance machinery, no Morita theory needed at all, despite `MP_2` naively looking like a
matrix-ring corollary of `MP_1`. `MP_7` (arbitrary-idempotent corner) is proved directly, the
stronger unconditional form of DART's `MP_8`; `MP_8` and `MP_10` are then free specializations via
the generic `MP_8_of_MP_7`/`MP_10_of_MP_3` bridges. -/

/-- **Matrix rings.** Direct: `Matrix (Fin n) (Fin n) R` is definitionally `Fin n → Fin n → R`,
finite whenever `R` is (no Morita theory, and no need for `MP_2_of_MP_1`). -/
@[dart_metaproperty]
theorem MP_2_P_43 : MP_2 P_43 := by
  dsimp [MP_2, P_43, RingProperty.left]
  intro R _ n _ _
  change Finite (Fin n → Fin n → R)
  infer_instance

/-- **Subrings.** Direct: a subring is a subtype of a finite type. -/
@[dart_metaproperty]
theorem MP_3_P_43 : MP_3 P_43 := by
  dsimp [MP_3, P_43, RingProperty.left]
  intro R _ S _
  infer_instance

/-- **Quotients.** Direct: the quotient map `R.ringCon.mk'` is surjective, so the (finite) image
of a finite type is finite. -/
@[dart_metaproperty]
theorem MP_4_P_43 : MP_4 P_43 := by
  dsimp [MP_4, P_43, RingProperty.left]
  intro R _ I _ _
  exact Finite.of_surjective I.ringCon.mk' I.ringCon.mk'_surjective

/-- **Finite products.** Direct: a finite product of finite types is finite. -/
@[dart_metaproperty]
theorem MP_5_P_43 : MP_5 P_43 := by
  dsimp [MP_5, P_43, RingProperty.left]
  intro ι _ _ R _ _
  infer_instance

/-- **The corner `eRe` for an arbitrary idempotent.** Direct: `idem.Corner` unfolds to the subtype
`↥(Subsemigroup.corner e)` of `R`, a subtype of a finite type. No fullness hypothesis needed.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000043`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_43 : MP_7 P_43 := by
  dsimp [MP_7, P_43, RingProperty.left]
  intro R _ e idem _
  unfold IsIdempotentElem.Corner
  infer_instance

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_43` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_43 : MP_8 P_43 := MP_8_of_MP_7 MP_7_P_43

/-- **Morita invariance.** Free from `MP_2_P_43`/`MP_8_P_43` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_43 : MP_1 P_43 := MP_1_of_MP_2_and_MP_8 MP_2_P_43 MP_8_P_43

/-- **Localizations.** Direct: `Localization S = OreLocalization S R` is (definitionally) a
quotient of `R × S`, and the quotient map `(r, s) ↦ r /ₒ s` is surjective, so the localization of
a finite ring is finite. -/
@[dart_metaproperty]
theorem MP_9_P_43 : MP_9 P_43 := by
  dsimp [MP_9, P_43, RingProperty.left]
  intro R _ S _ _
  have hsurj : Function.Surjective (fun x : R × S ↦ (x.1 /ₒ x.2 : Localization S)) := by
    intro q
    induction q using OreLocalization.ind with
    | _ r s => exact ⟨(r, s), rfl⟩
  exact Finite.of_surjective _ hsurj

/-- **The center.** A free specialization of `MP_3_P_43` via the generic `MP_10_of_MP_3` bridge. -/
@[dart_metaproperty]
theorem MP_10_P_43 : MP_10 P_43 := MP_10_of_MP_3 MP_3_P_43

/-- **`MP_13` (adic completion) holds for `P_43`** (finite), DART-unrecorded.  A finite
ring is Artinian, so `I ⊇ I² ⊇ ⋯` stabilizes and `R̂ ≅ R ⧸ Iᴺ` (`MP_13_of_MP_4_of_stable`), a
quotient of a finite ring. -/
@[dart_metaproperty]
theorem MP_13_P_43.{u} : MP_13.{u} P_43 :=
  DartLean.MP_13_of_MP_4_of_stable MP_4_P_43 fun {A} _ hA I _ _ => by
    have : Finite A := hA
    have : IsArtinianRing A := isArtinian_of_finite
    obtain ⟨N, -, hN⟩ := DartLean.exists_pow_stable_of_isArtinianRing I
    exact ⟨N, hN⟩

end DartLean
