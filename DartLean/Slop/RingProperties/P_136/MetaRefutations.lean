module

public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.RingTheorems.T_465
public import DartLean.Slop.RingTheorems.T_356
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.RingProperties.P_133.Meta
public import DartLean.Slop.RingProperties.P_134.Meta
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.RingProperties.P_136.Def

@[expose] public section

/-! # Metaproperty refutations for `P_136`

Hand-written `not_MP_<k>_P_136` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-- **A field is excellent.**  Quasi-excellent by `P_135_of_field`; universally catenary because a
field is Noetherian and Cohen–Macaulay (it is regular local), and a Noetherian Cohen–Macaulay ring
is universally catenary — Matsumura Theorem 17.9, `isUniversallyCatenaryRing_of_isCohenMacaulayRing`
(`DartLean/Slop/Dimension/Catenary.lean`). -/
theorem P_136_of_field (K : Type u) [Field K] : P_136.left K := by
  have : IsCohenMacaulayLocalRing K := isCohenMacaulayLocalRing_of_isRegularLocalRing
  have : IsCohenMacaulayRing K := IsCohenMacaulayRing.of_isCohenMacaulayLocalRing K
  exact ⟨inferInstance, ⟨(P_133_of_field K).2, (P_134_of_field K).2⟩,
    isUniversallyCatenaryRing_of_isCohenMacaulayRing⟩

/-- **Arbitrary products — REFUTED.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000136`).

Free from the Grothendieck conjunct alone, exactly as for `P_133` and `P_135`: every `𝔽₂` is
excellent, but `∏_ℕ 𝔽₂` is not Noetherian (`not_isNoetherianRing_booleanWitness`) and
`IsGrothendieckRing` bundles `IsNoetherianRing`.

This deliberately does **not** resolve `MP_6` for either of the other two conjuncts.  `MP_6 P_132`
(universal catenarity) is a standing ultraproduct wall, and `MP_6 P_134` (J-2) is a
separate, differently-shaped question, refuted by `not_MP_6_P_134`; neither is re-attempted here,
because the Noetherian failure already settles `P_136` itself. -/
@[dart_metaproperty]
theorem not_MP_6_P_136 : ¬ MP_6.{u} P_136 :=
  not_MP_6_of_booleanWitness (P_136_of_field _) fun h =>
    not_isNoetherianRing_booleanWitness h.2.1.1.1

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000136`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000136` ("excellent") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_136.left R` forces `IsMulCommutative R`.  The
witness ring is `QWitness.{u}` (`ULift ℚ`, a field, hence excellent by `P_136_of_field`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

/-- **`MP_11` ("is local") is FALSE for `P_136` (excellent).**  DART-unrecorded (DaRT leaves
`METAPROP_000011` blank).  The Noetherian conjunct is not stalk-local: every stalk of the Boolean
ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which is excellent (`P_136_of_field`), while `∏_ℕ 𝔽₂` is not
Noetherian (`not_MP_11_of_forces_isNoetherianRing`).  This is the cheap refutation; Heitmann's locally excellent,
non-Nagata PID (J. Pure Appl. Algebra 226 (2022) 106985, Prop. 2.5) would be the *interesting*
witness, with every stalk excellent rather than a field. -/
@[dart_metaproperty]
theorem not_MP_11_P_136.{u} : ¬ MP_11.{u} P_136 :=
  not_MP_11_of_forces_isNoetherianRing (fun h => (T_465 (T_356.mp (DartLean.P_136_imp_P_135 h)).1).1) P_136_of_field

end DartLean
