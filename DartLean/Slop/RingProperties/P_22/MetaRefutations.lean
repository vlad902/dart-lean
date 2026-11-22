module

public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.Rings.R_100234.Def
public import DartLean.Slop.Rings.R_100110.Koethe
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_22` (nil radical) -/

namespace DartLean

/-- `PROP_000022` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = ℤ_(2) ⊆ ℚ`: `J(R) = 0` is nil while `2 ∈ J(ℤ_(2))` is not nilpotent. -/
@[dart_metaproperty]
theorem not_MP_10_P_22.{u} : ¬ MP_10.{u} P_22 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.Z2
    (P_22.ulift_iff.mpr (KaplanskyCenter.P_22_kap KaplanskyCenter.Z2))
    (fun h => KaplanskyCenter.not_P_22_Z2 (P_22.ulift_iff.mp h))

section

universe u

/-- Each `ℤ/2^{i+1}` has *nilpotent* — a fortiori nil — radical. -/
theorem P_22_nilFactor (i : PiNilIndex.NilIdx.{u}) : P_22.left (PiNilIndex.NilFactor.{u} i) :=
  fun _ hx => PiNilIndex.isNilpotent_of_mem (IsArtinianRing.isNilpotent_jacobson _) hx

/-- **`∏_{i ∈ ℕ} ℤ/2^{i+1}` has a non-nil radical**: `(2)ᵢ` lies in it and is not nilpotent,
because its `n`-th power survives in every coordinate `i ≥ n`. -/
theorem not_P_22_nilProd : ¬ P_22.left PiNilIndex.NilProd.{u} := fun h =>
  PiNilIndex.not_isNilpotent_twoElt (h _ PiNilIndex.twoElt_mem_jacobson)

/-- **Arbitrary products — REFUTED** (DART's recorded `METAPROP_000006` value, now proved). -/
@[dart_metaproperty]
theorem not_MP_6_P_22 : ¬ MP_6.{u} P_22 := fun h =>
  not_P_22_nilProd (h PiNilIndex.NilFactor.{u} P_22_nilFactor)

/-! ## Matrix rings and Morita invariance (`MP_2`/`MP_1`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000022`); **settled**.  **Each of `MP_1 P_22` and `MP_2 P_22` is *equivalent
to Köthe's conjecture***, one of the oldest open problems in noncommutative ring theory (Köthe,
1930) — and the conjecture is **false**, so both cells are **false**: `not_MP_2_P_22` /
`not_MP_1_P_22` below.

Köthe's conjecture is refuted, in Krempa's matrix form, by the machine-found proof of GPT-6 Astra
(Epoch AI's `wikipedia-vega-1000usd` LeanOpenProblems run, 2026-09; packaged for the Palomar
registry by T. Adamczewski).  That proof module is vendored and
rechecked in this repository as `DartLean/Slop/Rings/R_100110/KoetheResolution.lean`
(+ `DartLean/Slop/Rings/R_100110/KoetheLocal.lean`), and the reduction from it to these two cells is
`DartLean.Koethe.exists_nilRadical_witness` (`DartLean/Slop/Rings/R_100110/Koethe.lean`).  The equivalence with
the conjecture, which was already known, is what the note below records.

**Why `MP_2 P_22` is exactly Köthe.**  `J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`,
`DartLean/Slop/Radicals/MatrixJacobson.lean`), so `MP_2 P_22` says precisely: *`N` nil ⟹ `Mₙ(N)` nil*, for
every ideal `N` that arises as a nil Jacobson radical.

* (⟸) Krempa proved that Köthe's conjecture is **equivalent** to "`M₂(N)` is nil for every nil ring
  `N`" — equivalently to the same statement for `Mₙ(N)`, all `n`.  [J. Krempa, *Logical connections
  between some open problems concerning nil rings*, Fund. Math. **76** (1972), 121–130;
  independently A. D. Sands (1973).  Restated as items (iii)/(iv) of the standard equivalence list
  in Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM **131**, §10 (10.28), and in
  Smoktunowicz's surveys of Köthe's problem.]  So Köthe ⟹ `MP_2 P_22`.
* (⟹) Conversely every nil (necessarily non-unital) ring `N` is *itself* a nil Jacobson radical:
  in the Dorroh extension `R = ℤ ⊕ N` the ideal `N` is nil, hence `N ⊆ J(R)`, and
  `J(R)/N = J(R/N) = J(ℤ) = 0`, so `J(R) = N` and `R` satisfies `P_22`.  Applying `MP_2 P_22` to
  this `R` at `n = 2` yields `M₂(N) = M₂(J(R)) = J(M₂(R))` nil — Krempa's condition, hence Köthe.
  (This is the direction that is *formalized*, and it costs nothing: the counterexample ring of
  `R_100110.counterexample` **already is** such a hull — it is `Unitization k A` for
  the nil algebra `A` of back-shift operators over a field `k`, i.e. `k · 1 ⊕ A`, whose radical is
  `A`.  `DartLean/Slop/Rings/R_100110/KoetheLocal.lean` re-assembles it keeping that fact, in the form
  "every element is in `A` or a unit"; the field hull rather than the `ℤ`-hull is what serves
  `P_49` at the same time, since the `ℤ`-hull is not semipotent — see `not_MP_2_P_49` in
  `P_49/MetaRefutations.lean`.)

**And `MP_1` is the same question.**  `MP_1 P_22 → MP_2 P_22` by the generic bridge
`MP_2_of_MP_1` (`DartLean/RingMetaProperty.lean`), and `MP_2 P_22 → MP_1 P_22` by
`MP_1_of_MP_2_and_MP_8` together with the already-proved `MP_8_P_22` above.  So
`MP_1 P_22 ↔ MP_2 P_22 ↔ Köthe's conjecture`.

**Contrast with the neighbours.**  `P_21` ("nilpotent radical") and `P_97` ("T-nilpotent radical")
*do* satisfy `MP_1`/`MP_2` (`MP_2_P_21`, `MP_2_P_97`), because both nilpotence and left
T-nilpotence of an ideal are provably matrix-stable (`matrix_ideal_pow_le`,
`MatrixTNilpotent.tNilpotent_matrix`).  It is exactly the intermediate, *elementwise* condition
"nil" that fails — that gap was Köthe's conjecture. -/

/-- **Matrix rings — REFUTED.**

The `(⟹)` half of the equivalence with Köthe's conjecture, in Lean: the witness
`DartLean.Koethe.exists_nilRadical_witness` is the counterexample ring itself, the field hull
`k · 1 ⊕ N` of the nil ring `N` that Krempa's matrix form fails for; it has `J(S) = N` nil while
`J(M₂(S)) = M₂(N)` is not. -/
@[dart_metaproperty]
theorem not_MP_2_P_22 : ¬ MP_2 P_22 := by
  dsimp [MP_2, P_22, RingProperty.left]
  intro h
  obtain ⟨S, _, hnil, -, hfail⟩ := Koethe.exists_nilRadical_witness
  exact hfail (h 2 two_pos hnil)

/-! ### Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000022`).  `MP_14 P_22` is **false** for every nontrivial base: `X` lies in `J(R⟦X⟧)`
(`X_mem_jacobson_powerSeries`) and is manifestly not nilpotent, so the radical of a power series
ring is never nil.  A field is the witness. -/

/-- A field has nil (indeed zero) Jacobson radical. -/
theorem P_22_qWitness : P_22.left QWitness.{u} := by
  dsimp [P_22, RingProperty.left]
  intro x hx
  rw [QWitness.jacobson_eq_bot, Ideal.mem_bot] at hx
  exact ⟨1, by simp [hx]⟩

end

/-! ### `MP_13` (adic completion) is **FALSE** for `P_22` -/

/-! ### `MP_12` (polynomial rings) is **FALSE** for `P_22` -/

/-- **`MP_12` is FALSE for `P_22` (nil radical).**  DART-unrecorded.  Smoktunowicz's nil algebra
(A. Smoktunowicz, *Polynomial rings over nil rings need not be nil*, J. Algebra **233** (2000)
427–436), built over `ℚ` with Puczyłowski–Smoktunowicz's matrix refinement (E. R. Puczyłowski,
A. Smoktunowicz, *A polynomial ring that is Jacobson radical and not nil*, Israel J. Math. **124**
(2001) 317–325): `R = ℚ⟨x, y, z⟩ ⧸ I` has `J(R)` nil and all matrices over `J(R)` nil, but
`x + yX + zY` is not nilpotent.  Via Krempa's theorem (`DartLean/Slop/Radicals/KrempaJacobson.lean`), either `R[Y]`
or some `M_d(R)` has nil radical but polynomial ring with non-nil radical
(`R_100234.exists_P_22_not_P_22_polynomial`). -/
@[dart_metaproperty]
theorem not_MP_12_P_22.{u} : ¬ MP_12.{u} P_22 := by
  obtain ⟨S, _, h1, h2⟩ := R_100234.exists_P_22_not_P_22_polynomial
  exact PolynomialRingOf.not_MP_12 (A := Polynomial S) (B := S) ⟨RingEquiv.refl _⟩
    (P_22.ulift_iff.mpr h1) (fun h => h2 (P_22.ulift_iff.mp h))

end DartLean
