module

public import DartLean.Slop.RingTheorems.T_100285
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_154.Def
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100301` — local, weak global dimension `≤ 1`, right uniform ⟹ right uniserial domain

**Citation** (`T_100301/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 6.18(4) (stated for local rings whose 2-generated right ideals are
flat).

`DIM_000005` is `weakGlobalDim R` (left modules).  No left–right symmetry of the weak global
dimension is needed: the right chain condition comes from flatness of 2-generated **left**
ideals.  If `x, y ≠ 0`, right uniformity gives `x v = y w ≠ 0`; the relation `x · v - y · w = 0`
in the flat left ideal `R v + R w` is trivial, `v = ∑ aⱼ tⱼ`, `w = ∑ bⱼ tⱼ`, `x aⱼ = y bⱼ`.
If some `aⱼ` or `bⱼ` is a unit then `x ∈ yR` or `y ∈ xR`; otherwise `v = F v + G w`,
`w = H v + L w` with `F, G, H, L ∈ J` force `w = 0`
(`FlatLocalChain.exists_mul_of_flat`).  Domain: `T_100285`.  `T_100301_le` is stated for
`≤ 1`, the tagged row `T_100301` for `= 1`. -/

variable {R : Type u} [Ring R]

open MulOpposite

/-- **T_100301**: weak global dimension `≤ 1` ∧ local ∧ right uniform ⟹ right uniserial domain. -/
theorem T_100301_le : weakGlobalDim R ≤ 1 ∧ P_23 R ∧ P_105.right R → P_154.right R := by
  rintro ⟨hw, hloc, -, hu⟩
  have : IsLocalRing R := hloc
  have hdom : P_8 R := T_100285_le ⟨hw, hloc⟩
  refine ⟨(SymmetricRingProperty.symmetric_iff' R P_8).mp hdom, UniserialOreDuo.P_76_of_LC ?_⟩
  -- right chain property of `R`, i.e. left chain property of `Rᵐᵒᵖ`
  intro x y
  by_cases hx : x = 0
  · exact Or.inl ⟨0, by simp [hx]⟩
  by_cases hy : y = 0
  · exact Or.inr ⟨0, by simp [hy]⟩
  have hI : Ideal.span {x} ≠ ⊥ := by simpa using hx
  have hJ : Ideal.span {y} ≠ ⊥ := by simpa using hy
  obtain ⟨e, ⟨hex, hey⟩, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hu _ _ hI hJ)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hex
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hey
  have huv : unop x * unop a = unop y * unop b := by
    rw [← unop_mul, ← unop_mul, hb]
  have h0 : unop x * unop a ≠ 0 := by
    rw [← unop_mul]
    exact fun h => he0 (unop_injective (by rw [h, unop_zero]))
  rcases FlatLocalChain.exists_mul_of_flat
      (isFlat_ideal_of_weakGlobalDim_le_one hw _) huv h0 with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨op t, by rw [← op_unop x, ht, op_mul, op_unop]⟩
  · exact Or.inr ⟨op t, by rw [← op_unop y, ht, op_mul, op_unop]⟩

/-- **T_100301** (`T_100301/LOG.yaml`), the row's exact value `1` of `T_100301_le`. -/
@[dart_ring_theorem]
theorem T_100301 : P_23 R ∧ P_105.right R ∧ weakGlobalDim R = 1 → P_154.right R :=
  fun ⟨h, hu, hw⟩ => T_100301_le ⟨hw.le, h, hu⟩

end DartLean
