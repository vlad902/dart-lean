module

public import DartLean.Slop.RingProperties.P_135.Meta
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.RingTheorems.T_465
public import DartLean.Slop.RingTheorems.T_356
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.ZeroRingWitness

@[expose] public section

/-! # Metaproperty refutations for `P_135`

Hand-written `not_MP_<k>_P_135` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-- **Arbitrary products — REFUTED.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000135`).

Free from the Grothendieck conjunct alone, exactly as for `P_133`: `IsGrothendieckRing` bundles
`IsNoetherianRing`, and `∏_ℕ 𝔽₂` is not Noetherian (`not_isNoetherianRing_booleanWitness`) even
though every `𝔽₂` is quasi-excellent.  Note this says **nothing** about `MP_6` for the J-2
conjunct on its own, which is refuted separately (`not_MP_6_P_134`). -/
@[dart_metaproperty]
theorem not_MP_6_P_135 : ¬ MP_6.{u} P_135 :=
  not_MP_6_of_booleanWitness (P_135_of_field _) fun h =>
    not_isNoetherianRing_booleanWitness h.2.1.1

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000135`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000135` ("quasi-excellent") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_135.left R` forces `IsMulCommutative R`.  The
witness ring is `QWitness.{u}` (`ULift ℚ`, a field, hence quasi-excellent by `P_135_of_field`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

/-- **`MP_11` ("is local") is FALSE for `P_135` (quasi-excellent).**  DART-unrecorded (DaRT leaves
`METAPROP_000011` blank).  The Noetherian conjunct is not stalk-local: every stalk of the Boolean
ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which is quasi-excellent (`P_135_of_field`), while `∏_ℕ 𝔽₂` is not
Noetherian (`not_MP_11_of_forces_isNoetherianRing`).  This is the cheap refutation; Heitmann's locally excellent,
non-Nagata PID (J. Pure Appl. Algebra 226 (2022) 106985, Prop. 2.5) would be the *interesting*
witness, with every stalk excellent rather than a field. -/
@[dart_metaproperty]
theorem not_MP_11_P_135.{u} : ¬ MP_11.{u} P_135 :=
  not_MP_11_of_forces_isNoetherianRing (fun h => (T_465 (T_356.mp h).1).1) P_135_of_field

end DartLean
