module

public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Socle.SocleZeroCells

@[expose] public section

namespace DartLean

/-- The socle of `ℤ` (on either side) is zero: the additive group is separated by homomorphisms
to `ℤ` (`socle_eq_bot_of_intHom_separating`). -/
theorem R_1_socle_op_eq_bot : Ring.socle R_1ᵐᵒᵖ = ⊥ :=
  socle_eq_bot_of_intHom_separating fun b hb =>
    ⟨(MulOpposite.opAddEquiv.symm : R_1ᵐᵒᵖ ≃+ ℤ).toAddMonoidHom, by
      simpa using fun h => hb (MulOpposite.unop_injective h)⟩

theorem R_1_socle_eq_bot : Ring.socle R_1 = ⊥ :=
  socle_eq_bot_of_intHom_separating fun _ hb => ⟨AddMonoidHom.id ℤ, hb⟩

/-- **`ℤ` does not have essential socle** (`PROP_000101`), left: its socle is zero. -/
@[dart_ring_property]
theorem not_P_101_left_R_1 : ¬ P_101.left R_1 := not_P_101_of_socle_eq_bot R_1_socle_eq_bot

/-- **`ℤ` does not have essential socle** (`PROP_000101`), right: its socle is zero. -/
@[dart_ring_property]
theorem not_P_101_right_R_1 : ¬ P_101.right R_1 := not_P_101_of_socle_eq_bot R_1_socle_op_eq_bot

end DartLean
