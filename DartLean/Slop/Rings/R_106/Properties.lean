module

public import DartLean.Slop.Rings.R_106.PeriodicAlgebraicFinite
public import DartLean.Slop.Rings.R_106.Def
public import DartLean.RingProperties.P_55.Def

@[expose] public section

/-! # `R_106`: ring-property facts

Proofs of `P_m` facts about `R_106` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_55_R_106 : P_55 R_106 := by
  dsimp [P_55, R_106]
  have hF := Field.toIsField R_106
  refine ⟨hF, ?_⟩
  have hAC : IsAlgClosed R_106 := by dsimp [R_106]; infer_instance
  exact @IsAlgClosed.of_ringEquiv R_106 _ R_106 hF.toField (RingEquiv.refl R_106) hAC

end

section

/-- `\bar F_2` is **periodic** (DART's `PROP_000151`, with DART's own reason): every element is
algebraic over the finite field `F_2`, hence lies in the finite subfield `F_2⟮x⟯`, of some
cardinality `q ≥ 2`, where `x ^ q = x`. -/
@[dart_ring_property]
theorem P_151_R_106 : P_151 R_106 := by
  dsimp [P_151, R_106]
  intro x
  exact exists_pow_eq_self_of_isAlgebraic (K := ZMod 2) (L := AlgebraicClosure (ZMod 2)) x

end

end DartLean
