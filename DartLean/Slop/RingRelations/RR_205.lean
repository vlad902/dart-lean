module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_206.Def
public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

namespace DartLean

namespace RR_205

/-- The projection `Γ_2(ℤ) → ℤ` reading off the first coordinate of the diagonal: first project
onto the diagonal ring `ℤ × ℤ` (`TrivSqZeroExt.fstRingHom`), then onto its first factor. -/
noncomputable def toInt : R_206 →+* ℤ :=
  (RingHom.fst ℤ ℤ).comp (TrivSqZeroExt.fstRingHom (ℤ × ℤ) R_206N)

theorem toInt_surjective : Function.Surjective toInt :=
  fun n => ⟨TrivSqZeroExt.inl (n, 0), by
    change (RingHom.fst ℤ ℤ) (TrivSqZeroExt.fstRingHom (ℤ × ℤ) R_206N (TrivSqZeroExt.inl (n, 0)))
      = n
    rw [TrivSqZeroExt.fstRingHom_apply, TrivSqZeroExt.fst_inl]
    rfl⟩

end RR_205

/-- `RINGRELATION_000205`: `RING_000001` (`ℤ`) `IMAGE_OF` `RING_000206` (the Kronecker algebra
`Γ_2(ℤ) = [[ℤ, ℤ × ℤ], [0, ℤ]]`), via the projection onto the first diagonal coordinate. -/
@[dart_ring_rel]
theorem RR_205 : ImageOf R_1 R_206 := ⟨RR_205.toInt, RR_205.toInt_surjective⟩

end DartLean
