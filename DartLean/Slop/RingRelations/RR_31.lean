module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_98.Def
public import DartLean.Slop.Rings.R_88.Def

@[expose] public section

namespace DartLean

namespace RR_31

/-- `ℚ[x_1,…,x_n] → ℝ[x_1,…,x_n]`, coefficientwise, then `Fin n ↪ ℕ` via `Fin.val`. -/
noncomputable def emb (prm : R_98.Param) : R_98 prm →+* MvPolynomial ℕ ℝ :=
  (MvPolynomial.rename (Fin.val (n := prm.n))).toRingHom.comp (MvPolynomial.map (Rat.castHom ℝ))

theorem emb_injective (prm : R_98.Param) : Function.Injective (emb prm) :=
  (MvPolynomial.rename_injective _ Fin.val_injective).comp
    (MvPolynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective)

end RR_31

/-- `RINGRELATION_000031`: `RING_000098` (`ℚ[x_1, …, x_n]`) `SUBRING_OF` `RING_000088`
(`ℝ[x_1, x_2, x_3, …]`). The map is `ℚ ↪ ℝ` coefficientwise, then the injection
`Fin n ↪ ℕ` renaming the variables. -/
@[dart_ring_rel]
theorem RR_31 : ∀ prm : R_98.Param, SubringOf (R_98 prm) R_88 :=
  fun prm => ⟨RR_31.emb prm, RR_31.emb_injective prm⟩

end DartLean
