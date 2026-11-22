module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Matrix.Morita
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_149` (countable ring)

DART records `PROP_000149` as having the metaproperties Morita invariance (`MP_1`), matrix
stability (`MP_2`), subrings (`MP_3`), quotients (`MP_4`), finite products (`MP_5`), the full
corner `eRe` (`MP_8`), localizations (`MP_9`), the center (`MP_10`), and polynomial rings
(`MP_12`); it records `MP_6` (arbitrary products) as *not* held, expected since an arbitrary
(infinite) product of nonzero countable rings is uncountable.

Every direct fact below is a swap of `Finite`/`Countable` on `P_43`'s (finite ring) proof of the
same metaproperty — `Countable` has the same `Subtype`/quotient-surjection/`Pi`/product closure
properties `Finite` does, via the analogous Mathlib instances/lemmas. `MP_12` is the one fact not
shared with `P_43` (a polynomial ring over a nonzero finite ring is already infinite, so DART
correctly does *not* record `MP_12` for `P_43`): `R[X] ≃ (ℕ →₀ R)` via
`Polynomial.toFinsuppIso`/`AddMonoidAlgebra.coeffEquiv`, and `ℕ →₀ R` is countable whenever `R` is
(`Mathlib.Data.Finsupp.Encodable`). `MP_7`/`MP_8`/`MP_10` again go through the stronger
unconditional `MP_7` (arbitrary idempotent, no fullness) with `MP_8`/`MP_10` as free
bridge-specializations. -/

/-- **Matrix rings.** Direct: `Matrix (Fin n) (Fin n) R` is definitionally `Fin n → Fin n → R`,
countable whenever `R` is (no Morita theory, and no need for `MP_2_of_MP_1`). -/
@[dart_metaproperty]
theorem MP_2_P_149 : MP_2 P_149 := by
  dsimp [MP_2, P_149, RingProperty.left]
  intro R _ n _ _
  change Countable (Fin n → Fin n → R)
  infer_instance

/-- **Subrings.** Direct: a subring is a subtype of a countable type. -/
@[dart_metaproperty]
theorem MP_3_P_149 : MP_3 P_149 := by
  dsimp [MP_3, P_149, RingProperty.left]
  intro R _ S _
  infer_instance

/-- **Quotients.** Direct: the quotient map `R.ringCon.mk'` is surjective, so the (countable)
image of a countable type is countable. -/
@[dart_metaproperty]
theorem MP_4_P_149 : MP_4 P_149 := by
  dsimp [MP_4, P_149, RingProperty.left]
  intro R _ I _ _
  exact I.ringCon.mk'_surjective.countable

/-- **Finite products.** Direct: a finite product of countable types is countable. -/
@[dart_metaproperty]
theorem MP_5_P_149 : MP_5 P_149 := by
  dsimp [MP_5, P_149, RingProperty.left]
  intro ι _ _ R _ _
  infer_instance

/-- **The corner `eRe` for an arbitrary idempotent.** Direct: `idem.Corner` unfolds to the subtype
`↥(Subsemigroup.corner e)` of `R`, a subtype of a countable type. No fullness hypothesis needed.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000149`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_149 : MP_7 P_149 := by
  dsimp [MP_7, P_149, RingProperty.left]
  intro R _ e idem _
  unfold IsIdempotentElem.Corner
  infer_instance

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_149` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_149 : MP_8 P_149 := MP_8_of_MP_7 MP_7_P_149

/-- **Morita invariance.** Free from `MP_2_P_149`/`MP_8_P_149` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_149 : MP_1 P_149 := MP_1_of_MP_2_and_MP_8 MP_2_P_149 MP_8_P_149

/-- **Localizations.** Direct: `Localization S = OreLocalization S R` is (definitionally) a
quotient of `R × S`, and the quotient map `(r, s) ↦ r /ₒ s` is surjective, so the localization of
a countable ring is countable. -/
@[dart_metaproperty]
theorem MP_9_P_149 : MP_9 P_149 := by
  dsimp [MP_9, P_149, RingProperty.left]
  intro R _ S _ _
  have hsurj : Function.Surjective (fun x : R × S ↦ (x.1 /ₒ x.2 : Localization S)) := by
    intro q
    induction q using OreLocalization.ind with
    | _ r s => exact ⟨(r, s), rfl⟩
  exact hsurj.countable

/-- **The center.** A free specialization of `MP_3_P_149` via the generic `MP_10_of_MP_3` bridge. -/
@[dart_metaproperty]
theorem MP_10_P_149 : MP_10 P_149 := MP_10_of_MP_3 MP_3_P_149

/-- **Polynomial rings.** Direct: `Polynomial R ≃ AddMonoidAlgebra R ℕ ≃ (ℕ →₀ R)`, and
`ℕ →₀ R` is countable whenever `R` is (`Mathlib.Data.Finsupp.Encodable`). -/
@[dart_metaproperty]
theorem MP_12_P_149 : MP_12 P_149 := by
  dsimp [MP_12, P_149, RingProperty.left]
  intro R _ _
  have e1 : Polynomial R ≃ AddMonoidAlgebra R ℕ := Equiv.refl _
  have e2 : AddMonoidAlgebra R ℕ ≃ (ℕ →₀ R) := AddMonoidAlgebra.coeffEquiv
  exact Countable.of_equiv (ℕ →₀ R) (e1.trans e2).symm

/-! ### `MP_14` (power series rings) is **FALSE** for `P_149` -/

/-- DaRT-unrecorded: `PROP_000149` (countable) **satisfies** `METAPROP_000015` (f.g. algebras).  A
finite-type `R`-algebra is a quotient of `R[X₁,…,Xₙ]`, which is countable when `R` is. -/
@[dart_metaproperty]
theorem MP_15_P_149 : MP_15 P_149 := by
  dsimp [MP_15, P_149, RingProperty.left]
  intro R _ A _ _ hft _ hR
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  have : Countable (MvPolynomial (Fin n) R) :=
    Countable.of_equiv _ (AddMonoidAlgebra.coeffEquiv (R := R) (M := Fin n →₀ ℕ)).symm
  exact hf.countable

end DartLean
