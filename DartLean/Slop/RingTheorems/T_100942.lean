module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Injectivity.IkedaNakayama
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100942` — dual ∧ ACC on annihilators ⟹ Noetherian (one-sided)

**No citation.**  A one-line observation; a search of DaRT's publications found no source stating
it as a result.

**Proof.**  In a right dual ring every right ideal `B` satisfies `B = r(l(B))`, so it is a right
annihilator; ACC on right annihilators is therefore ACC on right ideals
(`IkedaNakayama.isNoetherianRing_op_of_p91_right`).

**Strengthening.**  The converse `Noetherian ⟹ ACC on annihilators` holds in every ring
(`DistributiveNoetherianDuo.P_89_left_of_noetherian`), so under duality the two are equivalent
(`T_100942_iff`, `T_100942_left_iff`).  DaRT's base already has that converse, so the LOG row is the
implication. -/

variable {R : Type u} [Ring R]

/-- **T_100942** (side codes `3 ∧ 3 ⟹ 3`): *right dual ∧ ACC on right annihilators ⟹ right
Noetherian*. -/
@[dart_ring_theorem]
theorem T_100942 : P_91.right R ∧ P_89.right R → P_64.right R := fun ⟨h91, h89⟩ =>
  IkedaNakayama.isNoetherianRing_op_of_p91_right h91 h89

/-- Mirror of `T_100942` (side codes `2 ∧ 2 ⟹ 2`). -/
theorem T_100942_left : P_91.left R ∧ P_89.left R → P_64.left R := fun ⟨h91, h89⟩ => by
  have h91' : P_91.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp h91
  have h89' : P_89.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp h89
  exact (RingProperty.left_iff_right_op (P := P_64) R).mpr (T_100942 ⟨h91', h89'⟩)

/-- Strengthened form: for a right dual ring, ACC on right annihilators ⟺ right Noetherian. -/
theorem T_100942_iff (h91 : P_91.right R) : P_89.right R ↔ P_64.right R :=
  ⟨fun h89 => T_100942 ⟨h91, h89⟩,
    fun h64 => DistributiveNoetherianDuo.P_89_left_of_noetherian (R := Rᵐᵒᵖ) h64⟩

/-- Strengthened mirror: for a left dual ring, ACC on left annihilators ⟺ left Noetherian. -/
theorem T_100942_left_iff (h91 : P_91.left R) : P_89.left R ↔ P_64.left R :=
  ⟨fun h89 => T_100942_left ⟨h91, h89⟩,
    fun h64 => DistributiveNoetherianDuo.P_89_left_of_noetherian h64⟩

end DartLean
