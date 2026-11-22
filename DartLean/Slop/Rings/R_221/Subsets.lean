module

public import DartLean.Slop.Rings.R_221.Properties
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Ring
public import DartLean.Slop.Socle.SocleZeroCells

@[expose] public section

namespace DartLean

/-! # Subsets of `RING_000221`

DART records the Jacobson radical, the nilpotents, both singular ideals and both socles as `{0}`.
-/

/-- DART's `SUBSET_000001` (Jacobson radical) for `RING_000221`: `{0}` (`P_6_R_221`). -/
@[dart_ring_fact]
theorem R_221_jacobson_eq : Ring.jacobson R_221 = ⊥ := P_6_R_221

@[dart_ring_fact]
theorem R_221_nilpotents_eq : nilpotents R_221 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_221_singularIdeal_eq : singularIdeal R_221 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

@[dart_ring_fact]
theorem R_221_singularIdeal_op_eq : singularIdeal R_221ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- DART's `SUBSET_000008` (left socle) for `RING_000221`: `{0}`.  The coordinate evaluations
separate points into `ℤ`. -/
@[dart_ring_fact]
theorem R_221_socle_eq : Ring.socle R_221 = ⊥ :=
  socle_eq_bot_of_intHom_separating fun b hb => by
    by_contra hc
    push Not at hc
    exact hb (R_221.eq_zero_of_ev fun n => hc (R_221.ev n).toAddMonoidHom)

/-- DART's `SUBSET_000007` (right socle) for `RING_000221`: `{0}`; `R_221` is commutative. -/
@[dart_ring_fact]
theorem R_221_socle_op_eq : Ring.socle R_221ᵐᵒᵖ = ⊥ := by
  rw [socle_op_eq_map_toOpposite, R_221_socle_eq, Ideal.map_bot]

end DartLean
