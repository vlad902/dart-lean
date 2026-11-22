module

public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100779` — left perfect ∧ left principal ideal ring ⟹ right Kasch

**Citation.**  None; own proof.

**Generalization.**  Only "semilocal ∧ nil radical ∧ left PIR" is used (`T_100779_of_nil`,
`0:24 ∧ 0:22 ∧ 2:66 ⟹ 3:81`), so *right* perfect works as well as left perfect.  Modulo DaRT's
rules the three hypothesis sets "left perfect", "left Artinian" (`T_100779_artinian`) and
"semilocal ∧ nil radical" are equivalent in the presence of left PIR.

**Proof.**  `R` is left Noetherian with `R ⧸ J` Artinian and `J` nil, so `J` is nilpotent
(Levitzki) and `R` is left Artinian (Hopkins–Levitzki).
1. *Block condition* (`PIRBlocks.blockCond_of_isBezout`): `e R f ⊆ J` forces `e R f = 0` for
   idempotents `e, f`; so two local idempotents are orthogonal blocks or isomorphic.
2. *Every local column meets the right socle* (`PIRBlocks.exists_mul_jacobson_eq_zero`): for a
   local `e` take `m` maximal with `e Jᵐ ≠ 0` and `0 ≠ w ∈ e Jᵐ`, so `w J = 0`; some `w cᵢ ≠ 0`
   for a complete family `cᵢ`, the block condition makes `e ≅ cᵢ` (`a u = e`, `u a = cᵢ`) and
   `y = w cᵢ u` is a nonzero element of `R e` with `y J = 0`.
3. A maximal right ideal `T` misses a local idempotent `e` with `e T ⊆ J`; then `y T = y e T = 0`,
   so `R ⧸ T ≅ y R` embeds in `R_R`: `R` is right Kasch (`PIRBlocks.P_81_right`). -/

variable {R : Type u} [Ring R]

/-- **T_100779, generalized** (`0:24 ∧ 0:22 ∧ 2:66 ⟹ 3:81`): *a semilocal left principal ideal ring
with nil Jacobson radical is right Kasch.* -/
theorem T_100779_of_nil : P_24 R ∧ P_22 R ∧ P_66.left R → P_81.right R := fun ⟨h24, h22, h66⟩ =>
  have : IsPrincipalIdealRing R := h66
  have : IsArtinianRing R := PIRBlocks.isArtinianRing_of_nil h24 h22
  PIRBlocks.P_81_right

/-- **T_100779, Artinian form** (`2:63 ∧ 2:66 ⟹ 3:81`). -/
theorem T_100779_artinian : P_63.left R ∧ P_66.left R → P_81.right R := fun ⟨h63, h66⟩ =>
  have : IsArtinianRing R := h63
  have : IsPrincipalIdealRing R := h66
  PIRBlocks.P_81_right

/-- **T_100779** (matching `T_100779/LOG.yaml`, side codes `2:82 ∧ 2:66 ⟹ 3:81`): *a left perfect
left principal ideal ring is right Kasch.* -/
@[dart_ring_theorem]
theorem T_100779 : P_82.left R ∧ P_66.left R → P_81.right R := fun ⟨h82, h66⟩ =>
  T_100779_of_nil ⟨h82.1, fun _ hx => IsLeftTNilpotent.isNilpotent h82.2 hx, h66⟩

/-- **T_100779, mirror** (side codes `3:82 ∧ 3:66 ⟹ 2:81`): `T_100779` at `Rᵐᵒᵖ`. -/
theorem T_100779_right : P_82.right R ∧ P_66.right R → P_81.left R := fun h =>
  P_81.well_defined (RingEquiv.opOp R).symm (T_100779 (R := Rᵐᵒᵖ) h)

end DartLean
