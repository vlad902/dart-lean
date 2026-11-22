module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Modules.CoherentRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100412` — a commutative ring of global dimension `2` is normal

**Citation:** none (`citation: []`); no single published source was identified.  The local
ingredients are S. Glaz, *Commutative Coherent Rings*, LNM 1371, Springer (1989), §6.3 (a local
ring of global dimension `≤ 2` is a GCD domain).

**Proof** (`CoherentRules.localization_of_globalDimension_le_two`): `gl.dim R_𝔭 ≤ gl.dim R ≤ 2`
(`globalDimension_localization_le`), and a commutative local ring of global dimension `≤ 2` is a
domain (`GlazDimTwo.isDomain_of_globalDimension_le_two`) and a GCD domain
(`GlazDimTwo.isGCDMonoid_of_globalDimension_le_two`, via projectivity of `ker (R² → (a, b))`),
hence integrally closed.  This avoids the entry's route through T_100295 and T_100411.

**Statement vs entry:** generalized: global dimension `≤ 2` (`T_100412_le`; values `0`, `1` are
covered too), and only the **left** global dimension is used (mirror: `T_100412_right`). -/

variable {R : Type u} [Ring R]

/-- **T_100412, uniform form**: commutative ∧ left global dimension `≤ 2` ⟹ normal. -/
theorem T_100412_le (hcomm : P_1 R) (hgl : globalDimension.{u} R ≤ 2) : P_118 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact ⟨hcomm, fun p _ ↦ CoherentRules.localization_of_globalDimension_le_two hgl p⟩

/-- **T_100412**: commutative ∧ global dimension (left) `= 2` ⟹ normal. -/
@[dart_ring_theorem]
theorem T_100412 : P_1 R ∧ globalDimension.{u} R = 2 → P_118 R :=
  fun ⟨hcomm, hgl⟩ ↦ T_100412_le hcomm hgl.le

/-- The mirror of `T_100412`: **right** global dimension `2`. -/
theorem T_100412_right : P_1 R ∧ globalDimension.{u} Rᵐᵒᵖ = 2 → P_118 R := by
  rintro ⟨hcomm, hgl⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine T_100412 ⟨hcomm, ?_⟩
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R), hgl]

end DartLean
