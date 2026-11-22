module

public import DartLean.Slop.Injectivity.IkedaDuality
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100281` — right P-injective + DCC on right annihilators ⟹ left ACC on principal ideals

**Citation** (`T_100281/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 2.37 (2), using 2.37 (1): in a right P-injective ring `Ra = l(r(a))`.

**Statement vs entry.**  Same as the entry.  The proof works for every ring, so the mirror
(`P_95.left ∧ P_90.left ⟹ P_88.right`) holds as well and `LOG.yaml` records `symmetric: false`
(the entry said `symmetric: true`).

Proof.  DCC on right annihilators is ACC on left annihilators (`T_120_mirror`).  Every principal
left ideal `Ra` is the left annihilator `l(r(a))` (`exists_eq_mul_of_rightAnn_le`), so an
ascending chain `R a₀ ≤ R a₁ ≤ ⋯` gives an ascending chain `l(r(aₙ))`, which has a non-strict step;
there `R aₙ₊₁ ≤ R aₙ`. -/

variable {R : Type u} [Ring R]

/-- Left-handed core of **T_100281**: right P-injective + ACC on left annihilators ⟹ ACC on principal
left ideals. -/
theorem P_88_left_of_P_95_right_of_P_89_left (hp : P_95.right R) (hacc : P_89.left R) :
    P_88.left R := by
  refine wellFoundedGT_of_forall_exists_succ_le fun a => ?_
  choose g hspan using fun n => (a n).property.principal
  obtain ⟨n, hn⟩ := hacc
    (fun n => {x : R | ∀ y ∈ ({y : R | g n * y = 0} : Set R), x * y = 0})
    (fun n => ⟨_, rfl⟩) (fun n x hx y hy => by
      have hle : (a n : Ideal R) ≤ a (n + 1) := a.monotone (Nat.le_succ n)
      rw [hspan, hspan] at hle
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
      exact hx y (by simp only [Set.mem_ofPred_eq] at hy ⊢; rw [← hc, mul_assoc, hy, mul_zero]))
  refine ⟨n, ?_⟩
  have hmem : g (n + 1) ∈ {x : R | ∀ y ∈ ({y : R | g n * y = 0} : Set R), x * y = 0} :=
    hn fun y hy => hy
  obtain ⟨c, hc⟩ := exists_eq_mul_of_rightAnn_le hp fun x hx => hmem x hx
  change (a (n + 1) : Ideal R) ≤ a n
  rw [hspan, hspan, Ideal.span_le, Set.singleton_subset_iff]
  exact hc ▸ Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self (g n))

/-- **T_100281**: `P_95.right ∧ P_90.right ⟹ P_88.left`. -/
@[dart_ring_theorem]
theorem T_100281 : P_95.right R ∧ P_90.right R → P_88.left R :=
  fun ⟨hp, hd⟩ => P_88_left_of_P_95_right_of_P_89_left hp (T_120_mirror.mpr hd)

end DartLean
