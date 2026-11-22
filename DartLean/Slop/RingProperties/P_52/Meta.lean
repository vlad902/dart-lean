module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.Regular.CleanMatrix
public import DartLean.Slop.PowerSeries.PowerSeriesRegular

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_52` (clean rings)

DART records `MP_2` (matrix rings), `MP_4` (quotient rings), `MP_5`/`MP_6` (finite/arbitrary
products, the former via the generic `MP_5_of_MP_6` bridge). `MP_4`/`MP_5`/`MP_6` are proved
directly from the "sum of an idempotent and a unit" predicate itself
(`IsClean.surjective`/`isClean_pi` in `DartLean/Slop/Regular/StableRange.lean`).

`MP_2` (matrix rings) is a genuinely different, harder fact — Han–Nicholson's theorem that clean
rings pass to matrix rings, proved in `DartLean/Slop/Regular/CleanMatrix.lean` (`IsClean.matrix`) via a
general "two Peirce corners both clean ⟹ the whole ring is clean" lemma
(`isClean_of_corner_isClean`), *not* via Morita-equivalence machinery (which this repo's other
`MP_1`/`MP_2` attempts have found underdeveloped in Mathlib — see that file's module docstring). -/

/-- **Matrix rings over a clean ring are clean.** Han–Nicholson, *Extensions of clean rings*,
Comm. Algebra 29 (2001), 2589–2595. See `DartLean/Slop/Regular/CleanMatrix.lean` for the argument
(`IsClean.matrix`, built on the general Peirce-corner-gluing lemma
`isClean_of_corner_isClean`). -/
@[dart_metaproperty]
theorem MP_2_P_52 : MP_2 P_52 := by
  dsimp [MP_2, P_52, RingProperty.left]
  intro R _ n hn hR
  have hclean : IsClean R := hR
  exact hclean.matrix n hn

/-- **Quotients of clean rings are clean.** A one-liner from `IsClean.surjective`, which holds for
an arbitrary surjective ring hom — `MP_4`'s hypothesis `I ≠ ⊤` is never used. -/
@[dart_metaproperty]
theorem MP_4_P_52 : MP_4 P_52 := by
  dsimp [MP_4, P_52, RingProperty.left]
  intro R _ I _ hR
  have hcl : IsClean R := hR
  exact hcl.surjective I.ringCon.mk' I.ringCon.mk'_surjective

/-- **Arbitrary products of clean rings are clean.** `isClean_pi`, proved componentwise. -/
@[dart_metaproperty]
theorem MP_6_P_52 : MP_6 P_52 := by
  dsimp [MP_6, P_52, RingProperty.left]
  intro ι _ R _ hR
  exact isClean_pi hR

@[dart_metaproperty]
theorem MP_5_P_52 : MP_5 P_52 := MP_5_of_MP_6 MP_6_P_52

/-! ### Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000052`).

Han–Nicholson, *Extensions of clean rings*, Comm. Algebra **29** (2001) 2589–2595: `R` clean
implies `R⟦x⟧` clean.  Over `R⟦X⟧` the proof is a single line of bookkeeping, because
`constantCoeff : R⟦X⟧ ↠ R` has the ring-hom section `C` and units are detected on the constant
coefficient: write `constantCoeff a = e + u` in `R`, then `a = C e + (a - C e)` with `C e`
idempotent and `a - C e` of constant coefficient `u`, hence a unit of `R⟦X⟧`.

Sharp contrast with the polynomial column, where `MP_12 P_52` is DART-recorded **false**. -/

open PowerSeries in
/-- **Power series rings over a clean ring are clean.**  Han–Nicholson, *Extensions of clean
rings*, Comm. Algebra **29** (2001) 2589–2595 (`R` clean ⟹ `R⟦x⟧` clean; their general lemma is
that for an ideal `I ⊆ J(R)` with idempotents lifting mod `I`, `R` is clean iff `R/I` is — here
`I = (X)`, and the lifting is the ring-hom section `C`). -/
@[dart_metaproperty]
theorem MP_14_P_52 : MP_14 P_52 := by
  dsimp [MP_14, P_52, RingProperty.left]
  intro R _ hR a
  obtain ⟨e, u, he, hu, hae⟩ := hR (constantCoeff a)
  refine ⟨C e, a - C e, IsIdempotentElem.powerSeries_C he, ?_, by abel⟩
  refine isUnit_powerSeries_of_constantCoeff ?_
  have hcc : constantCoeff (a - C e) = u := by
    rw [map_sub, constantCoeff_C, hae]
    abel
  rw [hcc]
  exact hu

open AdicCompletion in
/-- **`MP_13` (adic completion) holds for `P_52`** (clean), DART-unrecorded.  Write
`π : R̂ → R ⧸ I`.  For `a ∈ R̂` choose `a' ∈ R` over `π a` and a clean decomposition `a' = e' + u'`;
lift the idempotent `π e'` to an idempotent `e ∈ R̂`
(`NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq`); then `π (a - e) = π u'` is a unit,
so `a - e` is a unit (`NCAdicCompletion.isUnit_of_isUnit_evalOneRingHom`). -/
@[dart_metaproperty]
theorem MP_13_P_52.{u} : MP_13.{u} P_52 := by
  intro R _ I _ _ hR a
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (NCAdicCompletion.evalOneRingHom I a)
  obtain ⟨e', u', he', hu', hsum⟩ := hR a'
  obtain ⟨e, he, hee⟩ :=
    NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq I (he'.map (Ideal.Quotient.mk I))
  refine ⟨e, a - e, he, NCAdicCompletion.isUnit_of_isUnit_evalOneRingHom I ?_, by noncomm_ring⟩
  rw [map_sub, hee, ← ha', ← map_sub, show a' - e' = u' by rw [hsum]; noncomm_ring]
  exact hu'.map _

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_52` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_52 : MP_16 P_52 := by
  refine ⟨{.all (.ex (.ex (.ex (.eqs {X 1 * X 1 - X 1, X 2 * X 3 - 1, X 3 * X 2 - 1,
    X 0 - X 1 - X 2}))))}, fun {R} _ _ ↦ ?_⟩
  have key : P_52.left R ↔
      ∀ a : R, ∃ e, e * e = e ∧ ∃ w, (a - e) * w = 1 ∧ w * (a - e) = 1 := by
    change (∀ a : R, ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u) ↔ _
    refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
    · obtain ⟨e, u, he, hu, rfl⟩ := h a
      obtain ⟨w, h1, h2⟩ := isUnit_iff_exists.mp hu
      exact ⟨e, he, w, by simpa using h1, by simpa using h2⟩
    · obtain ⟨e, he, w, h1, h2⟩ := h a
      exact ⟨e, a - e, he, isUnit_iff_exists.mpr ⟨w, h1, h2⟩, by abel⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
