module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_61.Def
public import DartLean.Slop.Polynomial.MvPolynomialFinTwoPolyEquiv

@[expose] public section

namespace DartLean

namespace RR_62

/-- `ℚ[x] ≃ ℚ[X_0]`, then `X_0 ↦ X_0` into `ℚ[X, Y]`, then localize at `(X, Y)`. -/
noncomputable def emb : Polynomial ℚ →+* R_61 :=
  (algebraMap Q2_61 R_61).comp
    ((MvPolynomial.rename (fun _ : Fin 1 => (0 : Fin 2))).toRingHom.comp
      (mvPolyFinOneEquiv ℚ).symm.toRingHom)

theorem emb_injective : Function.Injective emb :=
  R_61_algebraMap_injective.comp
    ((MvPolynomial.rename_injective _ (Function.injective_of_subsingleton _)).comp
      (mvPolyFinOneEquiv ℚ).symm.injective)

end RR_62

/-- `RINGRELATION_000062`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000061`
(`ℚ[X, Y]_{(X, Y)}`). The map identifies `ℚ[x]` with `ℚ[X_0] ⊆ ℚ[X, Y]` and includes the latter
into its localization at `(X, Y)`. -/
@[dart_ring_rel]
theorem RR_62 : SubringOf R_7 R_61 :=
  ⟨RR_62.emb, RR_62.emb_injective⟩

end DartLean
