module

public import DartLean.Slop.Annihilators.TopSimpleNonsingular
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100830` — top simple ∧ left nonsingular ⟹ left simple-injective

**Proof.**  Elementary; no literature source is known.  If the left socle is zero, `R` is
left simple-injective vacuously (no left ideal has a simple image).  Otherwise `R` is semisimple
(`T_100831`: a minimal left ideal of a left nonsingular ring is `R e`, `e ≠ 0` idempotent, so
`e ∉ J(R)`; top simple gives `1 = ∑ sᵢ e tᵢ` in the two-sided left socle), hence left
self-injective.  The Lean proof is `TopSimpleNonsingular.P_107_left`.
-/

variable {R : Type u} [Ring R]

/-- **T_100830** (matching `T_100830/LOG.yaml`, side codes `0:29 ∧ 2:73 ⟹ 2:107`): *a top simple,
left nonsingular ring is left simple-injective.* -/
@[dart_ring_theorem]
theorem T_100830 : P_29 R ∧ P_73.left R → P_107.left R := fun ⟨h29, h73⟩ =>
  TopSimpleNonsingular.P_107_left h29 h73

/-- **T_100830, mirror** (`0:29 ∧ 3:73 ⟹ 3:107`), applied to `Rᵐᵒᵖ`. -/
theorem T_100830_right : P_29 R ∧ P_73.right R → P_107.right R := fun ⟨h29, h73⟩ =>
  T_100830 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_29).mp h29, h73⟩

end DartLean
