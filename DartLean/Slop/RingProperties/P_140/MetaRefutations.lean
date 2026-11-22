module

public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.RingTheorems.T_348
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.RingProperties.P_135.Meta
public import DartLean.Slop.RingTheorems.T_358
public import DartLean.Slop.Framework.ZeroRingWitness

@[expose] public section

/-! # Metaproperty refutations for `P_140`

Hand-written `not_MP_<k>_P_140` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-- **A field is Nagata**: quasi-excellent by `P_135_of_field`, then DART's `LOG_000358`
(`T_358`, Stacks [07QV](https://stacks.math.columbia.edu/tag/07QV) / EGA IV 7.8.6). -/
theorem P_140_of_field (K : Type u) [Field K] : P_140.left K := T_358 (P_135_of_field K)

/-- **Arbitrary products — REFUTED.**  DART records `METAPROP_000006` **false** for `PROP_000140`,
with counterexample `RING_000057` = \(\prod_{i=1}^\infty F_2\); this is a formal confirmation of
that cell *using DART's own witness*.

Free from the Noetherian conjunct alone, exactly as for `P_133`/`P_135`/`P_136`: every `𝔽₂` is
Nagata (`P_140_of_field`), but `∏_ℕ 𝔽₂` — this repo's `BooleanWitness`, i.e. `RING_000057` — is not
Noetherian (`not_isNoetherianRing_booleanWitness`), and `PROP_000140` bundles Noetherianness.

Note this says **nothing** about the universally-Japanese conjunct `PROP_000139` on its own, which
carries no Noetherian hypothesis and is unresolved — see the discussion at the end of
`DartLean/Slop/RingProperties/P_139/Meta.lean`. -/
@[dart_metaproperty]
theorem not_MP_6_P_140 : ¬ MP_6.{u} P_140 :=
  not_MP_6_of_booleanWitness (P_140_of_field _) fun h =>
    not_isNoetherianRing_booleanWitness h.2.2

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000140`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000140` ("Nagata") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_140.left R` forces `IsMulCommutative R`.  The
witness ring is `QWitness.{u}` (`ULift ℚ`, a field, hence Nagata by `P_140_of_field`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

end

/-- **`MP_11` ("is local") is FALSE for `P_140` (Nagata).**  DART-unrecorded (DaRT leaves
`METAPROP_000011` blank).  The Noetherian conjunct is not stalk-local: every stalk of the Boolean
ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which is Nagata (`P_140_of_field`), while `∏_ℕ 𝔽₂` is not
Noetherian (`not_MP_11_of_forces_isNoetherianRing`).  This is the cheap refutation; Heitmann's locally excellent,
non-Nagata PID (J. Pure Appl. Algebra 226 (2022) 106985, Prop. 2.5) would be the *interesting*
witness, with every stalk excellent rather than a field. -/
@[dart_metaproperty]
theorem not_MP_11_P_140.{u} : ¬ MP_11.{u} P_140 :=
  not_MP_11_of_forces_isNoetherianRing (fun h => (T_348.mp h).1.1) P_140_of_field

end DartLean
