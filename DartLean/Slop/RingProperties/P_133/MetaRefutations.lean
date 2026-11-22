module

public import DartLean.Slop.RingProperties.P_133.Meta
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.RingTheorems.T_465
public import DartLean.Slop.Rings.R_100225.HochsterCuspPowerSeries
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.ZeroRingWitness

@[expose] public section

/-! # Metaproperty refutations for `P_133`

Hand-written `not_MP_<k>_P_133` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-- **Arbitrary products — REFUTED.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000133`).

`IsGrothendieckRing` bundles `IsNoetherianRing`, which infinite products destroy: every `𝔽₂` is a
G-ring, but `∏_ℕ 𝔽₂` is not Noetherian (`not_isNoetherianRing_booleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_6_P_133 : ¬ MP_6.{u} P_133 :=
  not_MP_6_of_booleanWitness (P_133_of_field _) fun h =>
    not_isNoetherianRing_booleanWitness h.2.1

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000133`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000133` ("Grothendieck") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_133.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence a G-ring), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-- **`MP_11` ("is local") is FALSE for `P_133` (Grothendieck).**  DART-unrecorded (DaRT leaves
`METAPROP_000011` blank).  The Noetherian conjunct is not stalk-local: every stalk of the Boolean
ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which is Grothendieck (`P_133_of_field`), while `∏_ℕ 𝔽₂` is not
Noetherian (`not_MP_11_of_forces_isNoetherianRing`).  This is the cheap refutation; Heitmann's locally excellent,
non-Nagata PID (J. Pure Appl. Algebra 226 (2022) 106985, Prop. 2.5) would be the *interesting*
witness, with every stalk excellent rather than a field. -/
@[dart_metaproperty]
theorem not_MP_11_P_133.{u} : ¬ MP_11.{u} P_133 :=
  not_MP_11_of_forces_isNoetherianRing (fun h => (T_465 h).1) P_133_of_field

/-- **`MP_14` (power series) is FALSE for `P_133` (G-ring).**  DART-unrecorded.

J. Nishimura, *On ideal-adic completion of Noetherian rings*, J. Math. Kyoto Univ. **21** (1981)
153–169, Example (5.3): Hochster's one-dimensional ring `R` (localization of
`𝔽₂[X_j², X_j³ ∣ j ∈ ℕ]` at the complement of `⋃ (X_j², X_j³)`) is a G-ring
(`R_100225.P_133_left`), but `R⟦T⟧` is not (`R_100225.not_P_133_left_powerSeries`): at
`Q_0 + (T)` the formal fibre over `(0)`, base-changed to `κ(0)(√c)` with
`c = Σ_{j ≥ 1} X_j² T^{2j}`, has the nonzero nilpotent `√c ⊗ 1 - 1 ⊗ Σ (X_j³/X_j²) T^j`.
See `DartLean/Slop/Rings/R_100225/`. -/
@[dart_metaproperty]
theorem not_MP_14_P_133.{u} : ¬ MP_14.{u} P_133 :=
  PowerSeriesOf.not_MP_14.{0, u} (⟨RingEquiv.refl _⟩ : PowerSeriesOf R_100225.PB R_100225.HRing)
    (P_133.ulift_iff.mpr R_100225.P_133_left)
    (fun h => R_100225.not_P_133_left_powerSeries (P_133.ulift_iff.mp h))

end DartLean
