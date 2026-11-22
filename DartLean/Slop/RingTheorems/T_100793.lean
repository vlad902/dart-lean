module

public import DartLean.Slop.FPF.FPFSocleDefectHelpers
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.Slop.RingProperties.P_101.Meta
public import DartLean.RingProperties.P_42.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100793` — right FPF ∧ essential right socle ⟹ stably finite

**Proof** (own work; no published source found).  Left-handed,
`x y = 1`, `e = 1 - y x`.  `FPFDefect.socle_mul_defect` (any cardinality): in a
left FPF ring `soc(_R R) · e = 0` (see `T_100792` for the outline).  Hence `R e ∩ soc = 0`
(an element `z = z e` of the socle is `z e = 0`), and an essential left socle forces `e = 0`
(`FPFDefect.mul_eq_one_comm_of_isEssential_socle`).  `Mₙ(R)` is left FPF (`MP_2_P_79`) with
essential left socle (`MP_2_P_101`), so every `Mₙ(R)` is Dedekind finite.

FPF and the socle must sit on the same side: `socle_mul_defect` only controls the socle on the FPF side.
-/

variable {R : Type u} [Ring R]

/-- Left-handed form: left FPF ∧ essential left socle ⟹ stably finite. -/
theorem T_100793_left : P_79.left R ∧ P_101.left R → P_42 R := by
  rintro ⟨hfpf, hS⟩
  exact FPFDefect.isStablyFiniteRing_of_matrix fun n hn =>
    ⟨fun h => FPFDefect.mul_eq_one_comm_of_isEssential_socle (MP_2_P_79 n hn hfpf)
      (MP_2_P_101 n hn hS) h⟩

/-- **T_100793** (matching `T_100793/LOG.yaml`, side codes `3:79 ∧ 3:101 ⟹ 0:42`): a right FPF ring
with essential right socle is stably finite. -/
@[dart_ring_theorem]
theorem T_100793 : P_79.right R ∧ P_101.right R → P_42 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr (T_100793_left (R := Rᵐᵒᵖ) h)

end DartLean
