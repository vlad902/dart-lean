module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_143.Def

@[expose] public section

namespace DartLean

/-- The `fst` projection of a trivial square-zero extension as a plain `RingHom`, needing only a
`Semiring` base (not the `CommSemiring` that `TrivSqZeroExt.fstHom`'s `AlgHom` version needs) —
`R_142` here is noncommutative. -/
def TrivSqZeroExt.fstRingHom' {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] : TrivSqZeroExt R M →+* R where
  toFun := TrivSqZeroExt.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

/-- The trivial-extension projection `TrivSqZeroExt (R_142 × ℚ) R_143N →+* (R_142 × ℚ)`, composed
with the first-coordinate projection: `R_143 prm →+* R_142`. -/
noncomputable def RR_107.proj (prm : R_143.Param) : R_143 prm →+* R_142 :=
  (RingHom.fst R_142 ℚ).comp (TrivSqZeroExt.fstRingHom' (R := R_142 × ℚ) (M := R_143N prm))

theorem RR_107.proj_surjective (prm : R_143.Param) : Function.Surjective (RR_107.proj prm) :=
  fun a => ⟨TrivSqZeroExt.inl (a, 0), rfl⟩

/-- `RINGRELATION_000107`: `RING_000142` (Kaplansky's right-not-left hereditary ring,
`R_93 ⊗_ℚ R_93`) `IMAGE_OF` `RING_000143` (Small's right hereditary, not-left semihereditary
ring, the triangular ring `[[R_142, R_142/L], [0, ℚ]] = TrivSqZeroExt (R_142 × ℚ) R_143N`), for every
parameter. The projection onto the top-left corner `R_142` is surjective. -/
@[dart_ring_rel]
theorem RR_107 : ∀ prm : R_143.Param, ImageOf R_142 (R_143 prm) := fun prm =>
  ⟨RR_107.proj prm, RR_107.proj_surjective prm⟩

end DartLean
