module

public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

namespace DartLean

/-!
# Chain conditions on annihilators in a domain

In a domain the left annihilator `l.ann X = {a | ∀ x ∈ X, a * x = 0}` of a set `X` takes only two
values: it is `Set.univ` when `X ⊆ {0}` and `{0}` otherwise.  A two-element poset has both chain
conditions, so every domain satisfies `P_89` (ACC on annihilators) and `P_90` (DCC on
annihilators), on both sides.
-/

section

variable {R : Type u} [Ring R] [IsDomain R]

omit [IsDomain R] in
theorem zero_mem_leftAnnihilator (X : Set R) : (0 : R) ∈ {a : R | ∀ x ∈ X, a * x = 0} :=
  fun x _ => zero_mul x

/-- In a domain a left annihilator containing a nonzero element is everything. -/
theorem leftAnnihilator_eq_univ {X : Set R} {a : R} (ha0 : a ≠ 0)
    (ha : a ∈ {a : R | ∀ x ∈ X, a * x = 0}) : {a : R | ∀ x ∈ X, a * x = 0} = Set.univ := by
  refine Set.eq_univ_of_forall fun b x hx => ?_
  have hx0 : x = 0 := (mul_eq_zero.1 (ha x hx)).resolve_left ha0
  rw [hx0, mul_zero]

/-- Every domain has ACC on left annihilators (`PROP_000089`). -/
theorem P_89_of_isDomain : P_89.left R := by
  intro f hann hmono
  have hzero : ∀ n, (0 : R) ∈ f n := by
    intro n
    obtain ⟨X, hX⟩ := hann n
    rw [hX]
    exact zero_mem_leftAnnihilator X
  by_cases hall : ∀ n, ∀ a ∈ f n, a = 0
  · exact ⟨0, fun a ha => by rw [hall 1 a ha]; exact hzero 0⟩
  · push Not at hall
    obtain ⟨n, a, ha, ha0⟩ := hall
    refine ⟨n, fun b _ => ?_⟩
    obtain ⟨X, hX⟩ := hann n
    rw [hX] at ha ⊢
    rw [leftAnnihilator_eq_univ ha0 ha]
    trivial

/-- Every domain has DCC on left annihilators (`PROP_000090`). -/
theorem P_90_of_isDomain : P_90.left R := by
  intro f hann hmono
  have hzero : ∀ n, (0 : R) ∈ f n := by
    intro n
    obtain ⟨X, hX⟩ := hann n
    rw [hX]
    exact zero_mem_leftAnnihilator X
  by_cases hk : ∃ k, ∀ a ∈ f k, a = 0
  · obtain ⟨k, hk⟩ := hk
    exact ⟨k, fun b hb => by rw [hk b hb]; exact hzero (k + 1)⟩
  · push Not at hk
    obtain ⟨a, ha, ha0⟩ := hk 1
    refine ⟨0, fun b _ => ?_⟩
    obtain ⟨X, hX⟩ := hann 1
    rw [hX] at ha ⊢
    rw [leftAnnihilator_eq_univ ha0 ha]
    trivial

/-- **Both sides at once**: a domain has ACC on left *and* on right annihilators, since `Rᵐᵒᵖ` is
again a domain. -/
theorem P_89_left_and_right_of_isDomain : P_89.left R ∧ P_89.right R :=
  ⟨P_89_of_isDomain, P_89_of_isDomain (R := Rᵐᵒᵖ)⟩

/-- **Both sides at once**: a domain has DCC on left *and* on right annihilators. -/
theorem P_90_left_and_right_of_isDomain : P_90.left R ∧ P_90.right R :=
  ⟨P_90_of_isDomain, P_90_of_isDomain (R := Rᵐᵒᵖ)⟩

end

end DartLean
