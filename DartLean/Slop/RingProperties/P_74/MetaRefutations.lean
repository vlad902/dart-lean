module

public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_74.Meta
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import DartLean.Slop.Framework.LocalMetaProperty
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

namespace DartLean

/-- **A ring with a central idempotent `e ∉ {0, 1}` has no faithful simple module.**

If `M` is a simple faithful `R`-module, the central idempotent `e` acts as an `R`-linear
endomorphism `f := (e • ·)` of `M` (centrality is exactly what makes `f` `R`-linear), and `f` is
idempotent as a map (`f ∘ f = f`, from `e * e = e`). By simplicity, `ker f = ⊥` or `⊤`:

* if `ker f = ⊤`, then `e • m = 0` for every `m`, so faithfulness forces `e = 0`;
* if `ker f = ⊥`, then `f` is injective, and `f (f m) = f m` for every `m` forces `f m = m`
  (apply injectivity to `f (f m) = f m`), i.e. `e • m = m` for every `m`, so faithfulness forces
  `e = 1`.

Either way `e ∈ {0, 1}`, contradiction. -/
theorem not_existsFaithfulSimpleModule_of_central_idempotent.{u} {R : Type u} [Ring R] {e : R}
    (he : IsIdempotentElem e) (hc : ∀ x : R, e * x = x * e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      IsSimpleModule R M ∧ FaithfulSMul R M := by
  rintro ⟨M, _, _, hsimple, hfaithful⟩
  let f : M →ₗ[R] M := {
    toFun := (e • ·)
    map_add' := smul_add e
    map_smul' := fun r m => by
      calc e • (r • m) = (e * r) • m := (mul_smul e r m).symm
        _ = (r * e) • m := by rw [hc r]
        _ = r • (e • m) := mul_smul r e m }
  have hff : ∀ m : M, f (f m) = f m := fun m => by
    change e • (e • m) = e • m
    rw [← mul_smul, he.eq]
  rcases eq_bot_or_eq_top (LinearMap.ker f) with hk | hk
  · apply h1
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hk
    refine eq_of_smul_eq_smul (α := M) (fun m => ?_)
    have hfm : f m = m := hinj (hff m)
    simpa [f] using hfm
  · apply h0
    refine eq_of_smul_eq_smul (α := M) (fun m => ?_)
    have hm : f m = 0 := LinearMap.mem_ker.mp (Submodule.eq_top_iff'.mp hk m)
    simpa [f] using hm

/-- The coordinate idempotent `pairIdem` of `PiPairWitness = ℚ × ℚ` witnesses failure of
primitivity: there is no faithful simple `PiPairWitness`-module. -/
theorem not_P_74_piPairWitness.{u} : ¬ P_74.left PiPairWitness.{u} :=
  not_existsFaithfulSimpleModule_of_central_idempotent
    pairIdem_isIdempotentElem pairIdem_central pairIdem_ne_zero pairIdem_ne_one

/-- DaRT: `PROP_000074` (primitive ring) is not stable under finite products
(`METAPROP_000005`), witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is primitive (a field is trivially primitive, via itself as a
faithful simple module) but the product is not, since it carries a nontrivial central
idempotent. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically.
DaRT does not record `METAPROP_000006` for `PROP_000074` (only `MP_5`). -/
@[dart_metaproperty]
theorem not_MP_5_P_74.{u} : ¬ MP_5.{u} P_74 :=
  not_MP_5_of_qWitness_pair P_74_qWitness not_P_74_piPairWitness

/-- `PROP_000074` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = ℤ_(2) ⊆ ℚ`: `R` is left primitive (`V` is a faithful simple module) while
`ℤ_(2)` is a commutative non-field (`T_168`). -/
@[dart_metaproperty]
theorem not_MP_10_P_74.{u} : ¬ MP_10.{u} P_74 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.Z2
    (P_74.ulift_iff.mpr (KaplanskyCenter.P_74_left KaplanskyCenter.Z2))
    (fun h => KaplanskyCenter.not_P_74_Z2 (P_74.ulift_iff.mp h))

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000074`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here over the zero ring every module is zero, so there is no simple faithful module at all, so the zero
ring fails `P_74` and `MP_7 P_74` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_74 : ¬ MP_7 P_74 := by
  refine not_MP_7_of_fails_on_subsingleton (P := P_74) ?_ P_74_qWitness
  rintro R _ hs ⟨M, _, _, hsimp, -⟩
  have : Subsingleton M := ⟨fun a b => by
    rw [← one_smul R a, ← one_smul R b, Subsingleton.elim (1 : R) 0, zero_smul, zero_smul]⟩
  exact (not_subsingleton_iff_nontrivial.2 hsimp.nontrivial) this

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000074`).  **`MP_14 P_74` is false for every nontrivial `R`**, by the standing
"`J(R⟦X⟧)` is always large" rule of this column (`DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`):

* a left primitive ring is semiprimitive — the Jacobson radical annihilates every semisimple
  module (`IsSemisimpleModule.jacobson_le_annihilator`), and a *faithful* one has zero
  annihilator, so `J(R) = 0` (Lam, *A First Course in Noncommutative Rings*, 2nd ed., (4.1));
* but `X ∈ J(R⟦X⟧)` for every ring `R` (`X_mem_jacobson_powerSeries`), so `R⟦X⟧` is never
  semiprimitive, hence never primitive.

Witness: a field, `QWitness = ULift ℚ` (`P_74_qWitness`).  Compare `¬ MP_14 P_6`
(semiprimitive) and `¬ MP_14 P_21`/`¬ MP_14 P_22` — the same one-line mechanism.  Contrast
the polynomial column, where `J(R[X])` is nil (Amitsur) and DART already records
`METAPROP_000012` false for `PROP_000074` with a different witness (`RING_000003`). -/

end

/-- **`MP_11` (locality) fails for `P_74`**, DART-unrecorded.  Every stalk of
`BooleanWitness` is a field, hence primitive (a field is a faithful simple module over itself); a
commutative primitive ring is a field (`T_168`), which `BooleanWitness` is not.  Engine:
`not_MP_11_of_boolean_witness`. -/
@[dart_metaproperty]
theorem not_MP_11_P_74 : ¬ MP_11.{u} P_74 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let := hK.toField
      exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance⟩)
    (fun h => by
      have h2 : IsDivisionRing BooleanWitness.{u} := T_168 ⟨⟨⟨mul_comm⟩⟩, Or.inl h⟩
      exact not_isField_booleanWitness ⟨h2.nontrivial.exists_pair_ne, mul_comm,
        fun ha => by
          obtain ⟨u, hu⟩ := h2.forall_isUnit _ ha
          exact ⟨↑u⁻¹, by rw [← hu]; simp⟩⟩)

end DartLean
