module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Metaproperty refutations for `P_125`

Hand-written `not_MP_<k>_P_125` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ### `MP_6` — refuted, with a mechanism of its own

The `Spec (∏_ℕ 𝔽₂) ≅ βℕ` obstruction that blocks `MP_6` for the other properties of this family does **not** apply here:
`∏_ℕ 𝔽₂` is a Boolean ring, so *every* prime of it is maximal and it is trivially Jacobson.  A
different, cheaper mechanism kills `MP_6 P_125` instead. -/

/-- **A Jacobson ring has nil Jacobson radical.**  `nilradical A` is radical, so
`(nilradical A).jacobson = nilradical A`; and every maximal ideal contains the nilradical, so
`Ring.jacobson A = (⊥).jacobson ≤ (nilradical A).jacobson`.  (This is the classical
"Jacobson ⟹ `J(R) = nil(R)`".) -/
theorem isNilpotent_of_mem_jacobson_of_isJacobsonRing {A : Type u} [CommRing A]
    [hj : IsJacobsonRing A] {x : A} (hx : x ∈ Ring.jacobson A) : IsNilpotent x := by
  have h1 : ((⊥ : Ideal A).radical).jacobson = (⊥ : Ideal A).radical :=
    hj.out (Ideal.radical_isRadical ⊥)
  have h2 : Ring.jacobson A ≤ (⊥ : Ideal A).radical := by
    rw [← Ideal.jacobson_bot, ← h1]
    exact Ideal.jacobson_mono bot_le
  exact mem_nilradical.mp (h2 hx)

/-- Each `ℤ/2^{i+1}` is a Jacobson ring: it is finite, hence Artinian, and Mathlib has
`[IsArtinianRing R] → IsJacobsonRing R`. -/
theorem P_125_nilFactor (i : PiNilIndex.NilIdx.{u}) : P_125.left (PiNilIndex.NilFactor.{u} i) :=
  ⟨inferInstance, inferInstance⟩

/-- **`∏_{i ∈ ℕ} ℤ/2^{i+1}` is not a Jacobson ring.**  The element `(2, 2, 2, …)` lies in the
Jacobson radical (`PiNilIndex.twoElt_mem_jacobson`, via `PiIdeal.jacobson_pi`) but is not
nilpotent — its `n`-th power survives in every coordinate `i ≥ n` — so `J ≠ nil` and the ring
cannot be Jacobson. -/
theorem not_P_125_nilProd : ¬ P_125.left PiNilIndex.NilProd.{u} := by
  rintro ⟨hc, hjac⟩
  have : IsJacobsonRing PiNilIndex.NilProd.{u} := hjac
  exact PiNilIndex.not_isNilpotent_twoElt
    (isNilpotent_of_mem_jacobson_of_isJacobsonRing PiNilIndex.twoElt_mem_jacobson)

/-- **Arbitrary products — REFUTED.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000125`).

Witness: the family `∏_{i ∈ ℕ} ℤ/2^{i+1}` (`DartLean/Slop/Products/PiNilpotencyIndex.lean`).  Each
factor is a finite local ring, hence Artinian, hence Jacobson; the product has an element of its
Jacobson radical with unbounded nilpotency index, hence non-nilpotent, so `J ≠ nil` and Jacobsonness
fails.  Note this refutation is *not* of the `Spec`-of-an-infinite-product kind that governs the
other properties of this family — the Boolean witness `∏_ℕ 𝔽₂` is Jacobson, so it is useless here. -/
@[dart_metaproperty]
theorem not_MP_6_P_125 : ¬ MP_6.{u} P_125 := fun h =>
  not_P_125_nilProd (h PiNilIndex.NilFactor.{u} P_125_nilFactor)

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000125`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000125` ("Jacobson") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_125.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence Artinian hence Jacobson), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

end DartLean
