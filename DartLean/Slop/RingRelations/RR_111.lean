module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_112.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000111`: `RING_000007` (`ℚ[x]`) `IMAGE_OF` `RING_000112` (`ℚ⟨a,b⟩/(a²)`).
The surjection `R_112.killA : a ↦ 0, b ↦ X`. -/
@[dart_ring_rel]
theorem RR_111 : ImageOf R_7 R_112 :=
  ⟨(R_112.killA : R_112 →+* Polynomial ℚ), fun p => ⟨Polynomial.aeval R_112.b p, by
    change R_112.killA _ = _
    rw [← Polynomial.aeval_algHom_apply, R_112.killA_b, Polynomial.aeval_X_left_apply]⟩⟩

end DartLean
