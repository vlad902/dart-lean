module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.AlgebraicNumbers

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000101`: `RING_000018` (algebraic numbers) `IMAGE_OF` `RING_000123` (Mori but
not Krull domain). The constant-coefficient map `R_123 → QBar` is surjective (`toQBar_surjective`,
via the section `constHom`), composed with `QBar ≃+* R_18`. -/
@[dart_ring_rel]
theorem RR_101 : ImageOf R_18 R_123 :=
  ⟨QBarEquivR18.toRingHom.comp toQBar, QBarEquivR18.surjective.comp toQBar_surjective⟩

end DartLean
