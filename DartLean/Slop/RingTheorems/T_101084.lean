module

public import DartLean.Slop.Socle.VRingRightNonsingularHelpers
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101084` — left co-Hopfian ∧ semiprimitive ⟹ left nonsingular

**Proof** (this project's own; a search of the held co-Hopfian and singular-ideal literature
found no source).  Let `R` be left co-Hopfian (`P_83`: `l(x) = 0 ⟹ x` a unit) and let
`Z = Z_l(R) = {z | l(z) essential}`, a two-sided ideal.
1. For `w ∈ Z`, `l(1 - w) = 0`: if `y (1 - w) = 0` then `y = y w`, and `R y ∩ l(w) = 0` with `l(w)`
   essential forces `y = 0` (`VRingRightNonsingular.eq_zero_of_mul_one_sub_eq_zero`).
2. Hence `1 - w` is a unit for every `w ∈ Z`.
3. For `z ∈ Z` and a maximal left ideal `m ∌ z`, `1 = x + s z` with `x ∈ m`; `s z ∈ Z`, so
   `x = 1 - s z` is a unit, contradicting `m ≠ R`.  So `Z ⊆ J(R)`
   (`CoHopfianSingular.mem_jacobson_of_isEssential`).
Semiprimitivity (`J(R) = 0`) then gives `Z = 0`.

The general fact is `Z_l(R) ⊆ J(R)` in every left co-Hopfian ring.  Semiprimitivity cannot be
weakened to semiprime: `Z ⊆ J` only kills `Z` when `J = 0`.  The mirror contains `T_100797`
(right V ∧ right co-Hopfian ⟹ right nonsingular), since a right V ring is semiprimitive. -/

namespace CoHopfianSingular

variable {R : Type u} [Ring R]

/-- **`Z_l(R) ⊆ J(R)` in a left co-Hopfian ring**: an element with essential left annihilator lies
in the Jacobson radical. -/
theorem mem_jacobson_of_isEssential (hC : P_83.left R) {z : R}
    (hz : IsEssential (leftAnnihilator {z})) : z ∈ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun m hm => ?_
  by_contra hzm
  have hlt : m < m ⊔ Ideal.span {z} :=
    lt_of_le_of_ne le_sup_left fun heq =>
      hzm (by rw [heq]; exact Submodule.mem_sup_right (Ideal.subset_span rfl))
  have htop : m ⊔ Ideal.span {z} = ⊤ := (Ideal.isMaximal_def.mp hm).2 _ hlt
  have h1 : (1 : R) ∈ m ⊔ Ideal.span {z} := by rw [htop]; trivial
  obtain ⟨x, hxm, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hx : x = 1 - s * z := eq_sub_of_add_eq hxy
  have hunit : IsUnit x := by
    rw [hx]
    exact hC _ fun y hy => VRingRightNonsingular.eq_zero_of_mul_one_sub_eq_zero
      (isEssential_leftAnnihilator_mul hz s) hy
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hxm hunit)

/-- A left co-Hopfian semiprimitive ring is left nonsingular. -/
theorem isLeftNonsingular (hC : P_83.left R) (hJ : P_6 R) : IsLeftNonsingular R :=
  fun _ hz => (Submodule.mem_bot R).mp (hJ ▸ mem_jacobson_of_isEssential hC hz)

end CoHopfianSingular

variable {R : Type u} [Ring R]

/-- **T_101084** (DaRT side codes `2:83 ∧ 0:6 ⟹ 2:73`): a left co-Hopfian semiprimitive ring is left
nonsingular. -/
@[dart_ring_theorem]
theorem T_101084 : P_83.left R ∧ P_6 R → P_73.left R := fun ⟨hC, hJ⟩ =>
  CoHopfianSingular.isLeftNonsingular hC hJ

/-- **T_101084, mirror** (`3:83 ∧ 0:6 ⟹ 3:73`): a right co-Hopfian semiprimitive ring is right
nonsingular. -/
theorem T_101084_right : P_83.right R ∧ P_6 R → P_73.right R := fun ⟨hC, hJ⟩ =>
  CoHopfianSingular.isLeftNonsingular (R := Rᵐᵒᵖ) hC
    ((SymmetricRingProperty.symmetric_iff' R P_6).mp hJ)

end DartLean
