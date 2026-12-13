module

public import DartLean.Slop.Injectivity.RightMininjectiveHelpers
public import DartLean.RingProperties.P_84.Def

@[expose] public section

universe u

namespace DartLean

open RightMin

variable {R : Type u} [Ring R]

/-! # `T_101896`: a left duo, left principally injective ring is right mininjective

*"ring is duo on the left AND ring is principally injective on the left ===> ring is mininjective
on the right"* (`T_101896/LOG.yaml`, side codes `2:84 ∧ 2:95 ⟹ 3:179`).

**Proof.**  No published source is known.  Left P-injectivity is `r(l(a)) = aR` (`P_95_iff`).
Let `kR` be a minimal right ideal and `r(k) ⊆ r(y)`, `y ≠ 0`.  Left duo makes `l(a)` right-closed,
hence `Rk ⊆ kR` and `Ry ⊆ yR`.  If `y ∉ kR`, then
`kR ∩ yR = 0` (both are simple, `mem_of_meet`), so for `a = k + y`, `x a = 0` forces `xk = xy = 0`;
P-injectivity gives `y = a c'`, whence `kc' = y(1 - c') ∈ kR ∩ yR = 0`, `c' ∈ r(k) ⊆ r(y)`,
and `y = kc' + yc' = 0`, a contradiction.  So `y = kc ∈ kR`, and `kc ∈ Rk` by left duo, which
is right mininjectivity (Nicholson–Yousif, Lemma 2.1). -/

theorem T_101896_key (hduo : ∀ I : Ideal R, I.IsTwoSided)
    (hpi : ∀ a b : R, (∀ x : R, x * a = 0 → x * b = 0) → ∃ c, b = a * c) (k y : R)
    (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k)
    (hy : ∀ m : R, k * m = 0 → y * m = 0) : ∃ c, y = c * k := by
  by_cases hyk : ∃ c, y = k * c
  · obtain ⟨c, rfl⟩ := hyk
    obtain ⟨s, hs⟩ := duo_r hduo k c
    exact ⟨s, hs⟩
  exfalso
  have hy0 : y ≠ 0 := fun h => hyk ⟨0, by simp [h]⟩
  have claim : ∀ c d : R, k * c = y * d → k * c = 0 := by
    intro c d h
    by_contra hne
    exact hyk (mem_of_meet hmin hy h (h ▸ hne))
  have hkR : ∀ x : R, ∃ c, x * k = k * c := fun x =>
    hpi k (x * k) (fun z hz => by rw [← mul_assoc]; exact duo_l hduo k hz x)
  have hyR : ∀ x : R, ∃ c, x * y = y * c := fun x =>
    hpi y (x * y) (fun z hz => by rw [← mul_assoc]; exact duo_l hduo y hz x)
  have hz : ∀ x : R, x * (k + y) = 0 → x * y = 0 := by
    intro x hx
    rw [mul_add] at hx
    obtain ⟨c1, h1⟩ := hkR x
    obtain ⟨c2, h2⟩ := hyR x
    have : k * c1 = y * (-c2) := by
      rw [mul_neg, ← h1, ← h2]
      exact eq_neg_of_add_eq_zero_left hx
    have h0 := claim _ _ this
    rw [h1] at hx
    rw [h0, zero_add] at hx
    exact hx
  obtain ⟨c', hc'⟩ := hpi (k + y) y hz
  have h1 : k * c' = y * (1 - c') := by
    have : y = k * c' + y * c' := by rw [← add_mul, ← hc']
    rw [mul_sub, mul_one]
    exact eq_sub_of_add_eq this.symm
  have h2 := claim _ _ h1
  have h3 := hy c' h2
  apply hy0
  rw [hc', add_mul, h2, h3, add_zero]

/-- **`T_101896`**: a left duo, left principally injective ring is right mininjective. -/
@[dart_ring_theorem]
theorem T_101896 : P_84.left R ∧ P_95.left R → P_179.right R := by
  rintro ⟨hduo, hpi⟩
  refine P_179_right_of_elem fun k y hk0 hmin hy => ?_
  exact T_101896_key hduo ((P_95_iff R).mp hpi) k y hmin hy

end DartLean
