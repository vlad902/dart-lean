module

public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.RingMetaProperty
public import DartLean.Slop.Products.PiNilpotencyIndex
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.RingTheory.Artinian.Ring

@[expose] public section

/-! # Hand-written refutations for `P_128` (rad-nil) -/

namespace DartLean

section

universe u

/-- Each `ℤ/2^{i+1}` is rad-nil: its radical is nilpotent (finite ⟹ Artinian), so `J ⊆ Nil`, and
`Nil ⊆ J` holds in every commutative ring. -/
theorem P_128_nilFactor (i : PiNilIndex.NilIdx.{u}) : P_128.left (PiNilIndex.NilFactor.{u} i) := by
  refine ⟨inferInstance, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  exact ⟨fun hx => PiNilIndex.isNilpotent_of_mem
      (IsArtinianRing.isNilpotent_jacobson _) hx,
    fun hx => PiNilIndex.mem_jacobson_of_isNilpotent hx⟩

/-- **`∏_{i ∈ ℕ} ℤ/2^{i+1}` is not rad-nil**: `(2)ᵢ` lies in the radical but is not nilpotent. -/
theorem not_P_128_nilProd : ¬ P_128.left PiNilIndex.NilProd.{u} := by
  rintro ⟨_hc, hset⟩
  have hmem : PiNilIndex.twoElt.{u} ∈ (Ring.jacobson PiNilIndex.NilProd.{u} : Set _) :=
    PiNilIndex.twoElt_mem_jacobson
  rw [hset] at hmem
  exact PiNilIndex.not_isNilpotent_twoElt hmem

/-- **Arbitrary products — REFUTED.**  The inclusion `J ⊆ Nil` needs a *uniform* nilpotency
degree, which the unbounded indices `i + 1` deny. -/
@[dart_metaproperty]
theorem not_MP_6_P_128 : ¬ MP_6.{u} P_128 := fun h =>
  not_P_128_nilProd (h PiNilIndex.NilFactor.{u} P_128_nilFactor)

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000128`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000128` ("rad-nil") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_128.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field, where `J = ⊥ = Nil`), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-- **A field is rad-nil**: `J(K) = ⊥` (`K` is simple as a module over itself) and a field has no
nonzero nilpotents, so both sides of `Nil(K) = J(K)` are `{0}`. -/
theorem P_128_of_field (K : Type u) [Field K] : P_128.left K := by
  refine ⟨inferInstance, ?_⟩
  have hj : Ring.jacobson K = ⊥ := IsSimpleModule.jacobson_eq_bot K K
  ext x
  simp only [SetLike.mem_coe, hj, Ideal.mem_bot, Set.mem_ofPred_eq]
  exact ⟨fun h => h ▸ IsNilpotent.zero, fun h => h.eq_zero⟩

end

end DartLean
