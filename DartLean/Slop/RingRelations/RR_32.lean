module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_98.Def
public import DartLean.Slop.Polynomial.MvPolynomialFinTwoPolyEquiv

@[expose] public section

namespace DartLean

namespace RR_32

/-- `ℚ[x] ≃ ℚ[x_1]`, then `x_1 ↦ x_1` into `ℚ[x_1, …, x_n]` (`n > 1`, so `Fin 1 ↪ Fin n`). -/
noncomputable def emb (prm : R_98.Param) : Polynomial ℚ →+* R_98 prm :=
  (MvPolynomial.rename (Fin.castLE prm.one_lt_n.le)).toRingHom.comp
    (mvPolyFinOneEquiv ℚ).symm.toRingHom

theorem emb_injective (prm : R_98.Param) : Function.Injective (emb prm) :=
  (MvPolynomial.rename_injective _ (Fin.castLE_injective prm.one_lt_n.le)).comp
    (mvPolyFinOneEquiv ℚ).symm.injective

end RR_32

/-- `RINGRELATION_000032`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000098`
(`ℚ[x_1, …, x_n]`, `n > 1`). The map identifies `ℚ[x]` with `MvPolynomial (Fin 1) ℚ` and includes
it via `Fin 1 ↪ Fin n`. -/
@[dart_ring_rel]
theorem RR_32 : ∀ prm : R_98.Param, SubringOf R_7 (R_98 prm) :=
  fun prm => ⟨RR_32.emb prm, RR_32.emb_injective prm⟩

end DartLean
