module

public import DartLean.Slop.RingTheorems.T_100237
public import DartLean.Slop.RingTheorems.T_59

@[expose] public section

universe u

namespace DartLean

/-! # `T_100257` — duo: right semihereditary ⟺ distributive ∧ right Rickart

**Source** (extended here, so not the rule's citation): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Theorem 7.34 (1)⟺(5).

**Generalization.**  The tagged `T_100257` (`T_100257/LOG.yaml`): the (⟸) direction of
`T_100257_iff` needs only *right duo ∧
left distributive ∧ right Rickart ⟹ right semihereditary* (no left duo, no right
distributivity); this goes beyond the source, whose proof runs through 7.20, 7.31 and 7.21
(coherence and flatness).  Here a finitely generated right ideal `Σ xᵢ R` gets a partition of
unity `Σ dᵢ = 1` with `dᵢ · I ⊆ xᵢ R`, making it a retract of `⊕ xᵢ R`
(`DartLean/Slop/Distributive/DuoDistributiveHereditary.lean`).  The (⟹) direction is `T_100237_2`, T_100244's
lemma (left duo + right distributive ⟹ left distributive) and `T_59`. -/

variable {R : Type u} [Ring R]

/-- **T_100257, generalization** (DaRT side codes `3, 2, 3 ⟹ 3`): right duo ∧ left distributive ∧
right Rickart ⟹ right semihereditary. -/
@[dart_ring_theorem]
theorem T_100257 : P_84.right R ∧ P_104.left R ∧ P_72.right R → P_71.right R := by
  rintro ⟨hduo, hd, hr⟩
  exact DuoDistributive.semihereditary_of_duo_of_distrib_right (R := Rᵐᵒᵖ) hduo
    ((RingProperty.left_iff_right_op R).mp hd) hr

/-- **T_100257** (DaRT side codes `1: 3 ⟺ 1, 3`): for a duo ring, right semihereditary ⟺
distributive (both sides) ∧ right Rickart (Tuganbaev 7.34 (1)⟺(5)). -/
theorem T_100257_iff :
    P_84.left R ∧ P_84.right R ∧ P_71.right R ↔ P_84.left R ∧ P_84.right R ∧ ((P_104.left R ∧ P_104.right R) ∧ P_72.right R) :=
  and_congr_right_iff.mpr fun hduo_0 => and_congr_right_iff.mpr fun hduo_1 => by
  have hduo : P_84.left R ∧ P_84.right R := ⟨hduo_0, hduo_1⟩
  constructor
  · intro hs
    have hdR : P_104.right R := (T_100237_2 ⟨hs, hduo.2⟩).1
    exact ⟨⟨DistributiveQuasiDuo.P_104_left_of_P_84_left_of_P_104_right hduo.1 hdR, hdR⟩,
      T_59 (R := Rᵐᵒᵖ) hs⟩
  · rintro ⟨⟨hdL, -⟩, hr⟩
    exact T_100257 ⟨hduo.2, hdL, hr⟩

end DartLean
