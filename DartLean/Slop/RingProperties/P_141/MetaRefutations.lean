module

public import DartLean.Slop.RingProperties.P_141.Meta
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Rings.R_131.Properties
public import DartLean.RingTheorems.T_65
public import DartLean.Slop.RingTheorems.T_355
public import DartLean.Slop.Framework.FiniteTypeRefutation
public import DartLean.Slop.RingProperties.P_141.PiPowerSeriesNotJ1
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiPowerSeries
public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Rings.R_100064.Def
public import DartLean.Slop.Rings.R_100054.Def
@[expose] public section

/-! # Hand-written refutations for `P_141` -/

namespace DartLean

/-- **Quotients — REFUTED**, witnessed by `RING_000131` and its dual numbers
`R_100064 = R_131[ε] ↠ R_131` (`ε ↦ 0`).  The dual numbers have *empty* regular
locus, which is open, so they are J-0 (`P_141_dualNumber`); `R_131` is not J-0 (J-0 + domain would
give J-1, `T_355`, refuted by `not_P_142_R_131`). -/
@[dart_metaproperty]
theorem not_MP_4_P_141.{u} : ¬ MP_4.{u} P_141 :=
  R_100064.imageOf.not_MP_4
    (P_141.ulift_iff.mpr (P_141_dualNumber _))
    (fun h => not_P_142_R_131 (T_355 ⟨P_141.ulift_iff.mp h, T_65 P_8_R_131⟩))

/-- **Finitely generated algebras — REFUTED** (Rule I from `not_MP_4_P_141`): `R_131` is a
finite-type algebra over its dual numbers `R_100064 = R_131[ε] ↠ R_131`, which are J-0
(`P_141_dualNumber`), while `R_131` is not. -/
@[dart_metaproperty]
theorem not_MP_15_P_141.{u} : ¬ MP_15.{u} P_141 :=
  R_100064.imageOf.not_MP_15
    (P_141.ulift_iff.mpr (P_141_dualNumber _))
    (fun h => not_P_142_R_131 (T_355 ⟨P_141.ulift_iff.mp h, T_65 P_8_R_131⟩))

/-! ### `MP_6` (arbitrary products) — **REFUTED** (`not_MP_6_P_141` below)

DART-unrecorded (`METAPROP_000006` has no record for `PROP_000141`); **formalized** in `DartLean/Slop/Rings/R_100054/Def.lean` on top of the
new `DartLean/Slop/Products/UltrafilterPiPrime.lean`.  The note below is the mathematical narrative; part
(b) is superseded by the formalization and records how the wall was actually crossed.

**(a) The statement is false.**  Witness `R = ∏_{n ∈ ℕ} ℤ`.  Every factor is J-1: `ℤ` is a
Dedekind domain, so every localization `ℤ_𝔭` is a DVR or a field, hence regular — Mathlib even has
the instance `IsDedekindDomain R → IsRegularRing R` — and `regularLocus ℤ = Set.univ` is open.
But `regularLocus (∏_ℕ ℤ)` is **not** open.

*A regular point.*  Fix a non-principal ultrafilter `𝔘` on `ℕ` and let
`I_𝔘 = {a | {i | a i = 0} ∈ 𝔘}`.  This is prime because `(∏_ℕ ℤ)/I_𝔘` is the ultrapower `*ℤ`,
a domain by Łoś.  It is even a **minimal** prime: if `a ∈ I_𝔘`, let `b` be the idempotent
indicator of `Z = {i | a i = 0} ∈ 𝔘`; then `a * b = 0`, and `b ∉ I_𝔘` because `{i | b i = 0} = Zᶜ`
is not in `𝔘`.  So any prime `Q ⊆ I_𝔘` has `a * b = 0 ∈ Q` and `b ∉ Q`, forcing `a ∈ Q`;
i.e. `I_𝔘 ⊆ Q`.  Now `∏_ℕ ℤ` is reduced, hence so is the local ring `(∏_ℕ ℤ)_{I_𝔘}`, whose unique
prime is therefore its nilradical `= 0`: the localization is a **field**, hence a regular local
ring.  So `I_𝔘 ∈ regularLocus (∏_ℕ ℤ)`.

*No regular neighbourhood.*  Let `D(f)` be any basic open containing `I_𝔘`, i.e. `f ∉ I_𝔘`, so
`A = {i | f i ≠ 0} ∈ 𝔘`.  For `i ∈ A` pick a prime `q i` not dividing `f i` (possible: `f i ≠ 0`
has finitely many prime divisors); off `A` put `q i = 2`.  Then `q̂ = [(q i)]` is a prime *element*
of the domain `*ℤ` (Łoś applied to "`q` is prime", true in every factor), so `(q̂)` is a nonzero
prime ideal, and its preimage `Q ⊆ ∏_ℕ ℤ` is a prime with `I_𝔘 ⊊ Q`.  Moreover `f ∉ Q`: `q̂ ∣ f̂`
would need `{i | q i ∣ f i} ∈ 𝔘`, but that set is disjoint from `A ∈ 𝔘`.  So `Q ∈ D(f)`.

Finally `Q ∉ regularLocus (∏_ℕ ℤ)`, because the stalk `(∏_ℕ ℤ)_Q` is not Noetherian: its quotient
by `I_𝔘 · (∏_ℕ ℤ)_Q` is `(*ℤ)_{(q̂)}`, and there `d = [(q i ^ i)]` is nonzero (the set where
`q i ^ i = 0` is empty) yet lies in `𝔪ⁿ` for every `n` (`q i ^ n ∣ q i ^ i` on the cofinite set
`{i ≥ n} ∈ 𝔘`), contradicting Krull's intersection theorem; a quotient of a Noetherian ring is
Noetherian, so `(∏_ℕ ℤ)_Q` is not.  And `IsRegularLocalRing` is `class … extends IsLocalRing R,
IsNoetherianRing R` in Mathlib (verified in `Mathlib/RingTheory/RegularLocalRing/Defs.lean`), so
it fails at `Q`.

Hence every basic open neighbourhood of the regular point `I_𝔘` contains a non-regular prime, and
`regularLocus (∏_ℕ ℤ)` is not open.

**(b) How it was formalized, and the one simplification that made it cheap.**  The
sketch above extracts a *prime element* `q̂` of the ultrapower `*ℤ` and pulls back `(q̂)`, which
needs Łoś.  That step is unnecessary: instead of asking for a prime of `*ℤ`, take the germ prime
of a **coordinatewise** family of primes,

  `Q_f = {a | pᵢ ∣ aᵢ for 𝒰-almost all i}`,  `pᵢ` any rational prime with `pᵢ > |fᵢ|`,

which is prime for the pure ultrafilter reason `{i | aᵢbᵢ ∈ 𝔮ᵢ} ⊆ {i | aᵢ ∈ 𝔮ᵢ} ∪ {i | bᵢ ∈ 𝔮ᵢ}`
(`UPi.germIdeal_isPrime`).  Since `pᵢ > |fᵢ|`, `f ∉ Q_f` automatically, so no "finitely many prime
divisors" argument inside the ultraproduct is needed either.  With that, **no Łoś theorem, no
`Filter.Germ`, and no ultraproduct ring is constructed anywhere** — everything happens among
ideals of `∏_ℕ ℤ` itself.  The remaining two ingredients are the ones the sketch names:

* `nilGerm 𝒰` dies in the stalk at any prime above it (`UPi.algebraMap_eq_zero_of_mem_nilGerm`),
  because the indicator idempotent of a set in `𝒰` escapes every such prime — this gives *both*
  the field stalk at `I_𝒰` and the "`d ≡ uⁿc` on a cofinite set" step;
* Krull's intersection theorem, `Ideal.iInf_pow_eq_bot_of_isLocalRing`, packaged as
  `UPi.not_isNoetherianRing_localization_of_deep`.

The whole refutation is ~200 lines.  The same machinery is what the parallel `MP_6` walls in
`P_131`/`P_132`/`P_134`/`MP_14_P_141` need, and should be reused there rather than re-derived. -/

/-- **`MP_6` (arbitrary products) — REFUTED.**  `∏_{n ∈ ℕ} ℤ` is a product of J-1 rings that is
not J-1: see `DartLean/Slop/Rings/R_100054/Def.lean` and the note above. -/
@[dart_metaproperty]
theorem not_MP_6_P_141 : ¬ MP_6.{u} P_141 := by
  intro h
  exact R_100054.not_P_141_PiZW.{u}
    (h (fun _ : R_100054.Ix.{u} => R_100054.ZW.{u}) fun _ => R_100054.P_141_ZW.{u})

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000141`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000141` ("J-1") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_141.left R` forces `IsMulCommutative R`.  The
witness ring is `QWitness.{u}` (`ULift ℚ`, a field, hence J-1 by `P_141_of_field`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

/-- **`MP_11` ("is local") is FALSE for `P_141` (J-1).**  DART-unrecorded.  Witness
`A = 𝔽₂·1 ⊕ ⨁_ℕ 𝔽₂[ε]` (`DualSeq.R`, `DartLean/Slop/Rings/R_100204/Def.lean`), the `k = 𝔽₂` case
of the ring `k ⋉ ⨁_ℕ k[t]/(t²)`.  Every prime of `A` is maximal
(`f²` is idempotent), so every stalk has a one-point spectrum and is trivially J-1; but the regular
locus of `A` contains the point at infinity (whose stalk is a field) and none of the coordinate
primes (whose stalks contain `εₙ ≠ 0` with `εₙ² = 0`), while every basic open around the point at
infinity contains cofinitely many coordinate primes. -/
@[dart_metaproperty]
theorem not_MP_11_P_141.{u} : ¬ MP_11.{u} P_141 := fun h =>
  DualSeq.not_isOpen_regularLocus.{u} (h (R := DualSeq.R.{u}) fun p _ => DualSeq.P_141_stalk p).2

/-- **Power series rings — REFUTED.**  DART-unrecorded.  `∏_ℕ ℚ` is von Neumann regular, so every
stalk is a field and it is J-1; but `(∏_ℕ ℚ)⟦X⟧ ≅ ∏_ℕ ℚ⟦X⟧` (`PiPowerSeries.lean`) is not J-1:
the nil-germ prime of a non-principal ultrafilter is a regular point, and every basic open around
it contains an order-growth prime `Q_f` with non-Noetherian stalk.  See
`DartLean/Slop/RingProperties/P_141/PiPowerSeriesNotJ1.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_141.{u} : ¬ MP_14.{u} P_141 :=
  not_MP_14_of_pi _ (fun _ : PiPowerSeriesJ1.Ix.{u} => QWitness.{u})
    PiPowerSeriesJ1.P_141_piQ.{u} PiPowerSeriesJ1.not_P_141_piQPowerSeries.{u}

end DartLean
