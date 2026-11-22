module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Slop.Polynomial.MvPolynomialFinTwoPolyEquiv

@[expose] public section

namespace DartLean

namespace RR_29

/-- `ℤ[x] ≃ ℤ[x_0]`, then `x_0 ↦ x_0` into the countably-many-variable ring. -/
noncomputable def emb : Polynomial ℤ →+* MvPolynomial ℕ ℤ :=
  (MvPolynomial.rename (fun _ : Fin 1 => (0 : ℕ))).toRingHom.comp (mvPolyFinOneEquiv ℤ).symm.toRingHom

theorem emb_injective : Function.Injective emb :=
  (MvPolynomial.rename_injective _ (Function.injective_of_subsingleton _)).comp
    (mvPolyFinOneEquiv ℤ).symm.injective

end RR_29

/-- `RINGRELATION_000029`: `RING_000006` (`ℤ[x]`) `SUBRING_OF` `RING_000167`
(`ℤ[x_0, x_1, x_2, …]`). The map identifies `ℤ[x]` with `ℤ[x_0] ≃ MvPolynomial (Fin 1) ℤ` and
includes it as the `x_0`-variable subring. -/
@[dart_ring_rel]
theorem RR_29 : SubringOf R_6 R_167 :=
  ⟨RR_29.emb, RR_29.emb_injective⟩

end DartLean
