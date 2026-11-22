module

public import DartLean.Slop.Injectivity.IkedaDuality
public import DartLean.RingProperties.P_76.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100309` — right uniserial + right P-injective ⟹ left uniserial

**Citation** (`T_100309/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 2.37 (9), using 2.37 (1): in a right P-injective ring `Ra = l(r(a))`.

**Statement vs entry.**  Same as the entry (`symmetric: false`: the mirror is the same theorem at
`Rᵐᵒᵖ`).

Proof.  Right annihilators `r(a)` are right ideals, hence comparable; `r(a) ⊆ r(b)` gives
`b ∈ l(r(a)) = Ra` (`exists_eq_mul_of_rightAnn_le`).  So principal left ideals form a chain, and
then so do all left ideals. -/

variable {R : Type u} [Ring R]

/-- Left-handed core of **T_100309**. -/
theorem P_76_left_of_P_76_right_of_P_95_right (hu : P_76.right R) (hp : P_95.right R) :
    P_76.left R := by
  -- principal left ideals are comparable
  have hpr : ∀ a b : R, b ∈ Ideal.span ({a} : Set R) ∨ a ∈ Ideal.span ({b} : Set R) := by
    intro a b
    have hker : ∀ c : R, ∀ y : Rᵐᵒᵖ,
        y ∈ LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op c)) ↔
          c * y.unop = 0 := fun c y => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul,
        ← MulOpposite.unop_inj]
      simp
    rcases hu (LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op a)))
      (LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op b))) with h | h
    · left
      obtain ⟨c, hc⟩ := exists_eq_mul_of_rightAnn_le hp (a := a) (b := b) fun x hx =>
        (hker b _).mp (h ((hker a (MulOpposite.op x)).mpr hx))
      exact Ideal.mem_span_singleton'.mpr ⟨c, hc.symm⟩
    · right
      obtain ⟨c, hc⟩ := exists_eq_mul_of_rightAnn_le hp (a := b) (b := a) fun x hx =>
        (hker a _).mp (h ((hker b (MulOpposite.op x)).mpr hx))
      exact Ideal.mem_span_singleton'.mpr ⟨c, hc.symm⟩
  intro I J
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hxI, hxJ⟩, ⟨y, hyJ, hyI⟩⟩ :=
    And.intro (IsConcreteLE.not_le_iff_exists.mp hcon.1) (IsConcreteLE.not_le_iff_exists.mp hcon.2)
  rcases hpr x y with h | h
  · exact hyI ((Ideal.span_singleton_le_iff_mem I).mpr hxI h)
  · exact hxJ ((Ideal.span_singleton_le_iff_mem J).mpr hyJ h)

/-- **T_100309**: `P_76.right ∧ P_95.right ⟹ P_76.left`. -/
@[dart_ring_theorem]
theorem T_100309 : P_76.right R ∧ P_95.right R → P_76.left R :=
  fun ⟨hu, hp⟩ => P_76_left_of_P_76_right_of_P_95_right hu hp

end DartLean
