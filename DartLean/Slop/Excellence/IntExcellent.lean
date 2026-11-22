module

public import DartLean.Slop.Excellence.DedekindExcellent
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

namespace DartLean

/-! # `ℤ` is excellent, and excellence ascends to its finite-type algebras

**Stacks [07QS](https://stacks.math.columbia.edu/tag/07QS)**: `ℤ` is excellent.  `ℤ` is a
principal ideal domain, hence a Dedekind domain, hence a *regular* Noetherian domain of Krull
dimension `≤ 1`, and it has characteristic zero — exactly the hypotheses of
`DartLean/Slop/Excellence/DedekindExcellent.lean`.

Everything downstream is the finite-type ascent of the three conjuncts, as in
`DartLean/Slop/Excellence/FieldExcellent.lean`: `IsGrothendieckRing.of_finiteType` (Stacks 07PV),
`IsJ2.of_finiteType` (Stacks 07QU) and `IsUniversallyCatenaryRing.of_finiteType`.  Since *every*
commutative ring is canonically a `ℤ`-algebra, `Algebra.FiniteType ℤ A` is just "`A` is a finitely
generated ring", so this covers every DART ring of the shape `ℤ[x₁,…,x_n]/I` — `ℤ[x]`, the rings
of integers of number fields, `ℤ[x]/(x²−1)`, …
-/

/-- **`ℤ` is a G-ring** (Stacks 07QS). -/
@[stacks 07QS]
theorem isGrothendieckRing_int : IsGrothendieckRing ℤ :=
  isGrothendieckRing_of_charZero_dimensionLEOne ℤ

/-- **`ℤ` is J-2** (Stacks 07QS). -/
@[stacks 07QS]
theorem isJ2_int : IsJ2 ℤ := isJ2_of_charZero_dimensionLEOne ℤ

/-- **`ℤ` is universally catenary** — it is a regular ring. -/
theorem isUniversallyCatenaryRing_int : IsUniversallyCatenaryRing ℤ :=
  isUniversallyCatenaryRing_of_isRegularRing ℤ

variable (A : Type) [CommRing A] [Algebra ℤ A] (hft : Algebra.FiniteType ℤ A)

include hft

/-- A finitely generated ring is a G-ring (Stacks 07PV over `ℤ`). -/
theorem isGrothendieckRing_of_finiteType_int : IsGrothendieckRing A :=
  isGrothendieckRing_int.of_finiteType hft

/-- A finitely generated ring is J-2 (Stacks 07QU over `ℤ`). -/
theorem isJ2_of_finiteType_int : IsJ2 A := isJ2_int.of_finiteType hft

/-- A finitely generated ring is universally catenary. -/
theorem isUniversallyCatenaryRing_of_finiteType_int : IsUniversallyCatenaryRing A :=
  isUniversallyCatenaryRing_int.of_finiteType hft

/-- **A finitely generated ring is excellent** (`PROP_000136`). -/
theorem P_136_of_finiteType_int : P_136 A := by
  dsimp [P_136]
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨isGrothendieckRing_of_finiteType_int A hft,
    isJ2_of_finiteType_int A hft⟩, isUniversallyCatenaryRing_of_finiteType_int A hft⟩

/-- **A finitely generated ring is universally Japanese** (`PROP_000139`), by Stacks 07QV. -/
theorem P_139_of_finiteType_int : P_139 A := by
  dsimp [P_139]
  exact ⟨⟨⟨mul_comm⟩⟩, universallyJapanese_of_isGrothendieckRing_of_isJ2
    (isGrothendieckRing_of_finiteType_int A hft) (isJ2_of_finiteType_int A hft)⟩

end DartLean
