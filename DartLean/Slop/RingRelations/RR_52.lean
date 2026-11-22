module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.AlgebraicNumbers

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000052`: `RING_000018` (algebraic numbers) `SUBRING_OF` `RING_000123` (Mori but
not Krull domain). `R_18 ≃+* QBar` (`QBarEquivR18.symm`) followed by the constant-series
embedding `constHom : QBar →+* R_123`. -/
@[dart_ring_rel]
theorem RR_52 : SubringOf R_18 R_123 :=
  ⟨constHom.comp QBarEquivR18.symm.toRingHom, constHom_injective.comp QBarEquivR18.symm.injective⟩

end DartLean
