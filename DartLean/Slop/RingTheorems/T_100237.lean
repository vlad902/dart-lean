module

public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_70.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100237` — right hereditary: right distributive ⟺ right duo

**Citation** (`T_100237/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Theorem 7.33 (and 7.32(2) for the generalization).

**Generalization.**  `T_100237_2` (`LOG_2.yaml`): *right semihereditary ∧ right duo ⟹ right
distributive ∧ reduced* (Tuganbaev 7.32(2) needs only the 2-generated right ideals projective,
which is what the Lean proof uses).  It gives the (⟸) direction of the entry.

Both directions are proved elementwise at a maximal right ideal, without rings of quotients; see
`DartLean/Slop/Distributive/DuoDistributiveHereditary.lean`. -/

variable {R : Type u} [Ring R]

/-- **T_100237, generalization** (DaRT side codes `3, 3 ⟹ 3, 0`): right semihereditary ∧ right duo
⟹ right distributive ∧ reduced. -/
@[dart_ring_theorem]
theorem T_100237_2 : P_71.right R ∧ P_84.right R → P_104.right R ∧ P_10 R := by
  rintro ⟨hs, hduo⟩
  have hp : ∀ x y : Rᵐᵒᵖ, Module.Projective Rᵐᵒᵖ (Ideal.span ({x, y} : Set Rᵐᵒᵖ)) :=
    fun x y => hs _ (Submodule.fg_span (Set.toFinite _))
  refine ⟨DuoDistributive.distrib_of_duo_of_projective (R := Rᵐᵒᵖ) hduo hp, ?_⟩
  have : IsReduced Rᵐᵒᵖ := DuoDistributive.isReduced_of_duo (R := Rᵐᵒᵖ) hduo fun a => by
    have := hp a a; rwa [Set.pair_eq_singleton] at this
  change IsReduced R
  refine ⟨fun x ⟨n, hn⟩ => MulOpposite.op_injective ?_⟩
  exact IsReduced.eq_zero _ ⟨n, by rw [← MulOpposite.op_pow, hn, MulOpposite.op_zero]⟩

/-- **T_100237** (DaRT side codes `3: 3 ⟺ 3`): for a right hereditary ring, right distributive ⟺
right duo (Tuganbaev 7.33). -/
@[dart_ring_theorem]
theorem T_100237 :
    P_70.right R ∧ P_104.right R ↔ P_70.right R ∧ P_84.right R :=
  and_congr_right_iff.mpr fun hh => ⟨fun hd => DuoDistributive.duo_of_distrib_of_hereditary (R := Rᵐᵒᵖ) hd hh,
    fun hduo => DuoDistributive.distrib_of_duo_of_projective (R := Rᵐᵒᵖ) hduo fun _ _ => hh _⟩

end DartLean
