module

public import DartLean.Slop.RingTheorems.T_100466
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_97.Def

import TauCeti.RingTheory.Jacobson.MulOpposite

/-! # Armendariz rings with annihilator ACC and nil radical

Nilpotent insertion gives ascending left annihilators along reversed products. Equality at
one step would propagate back from a zero power of the new factor, forcing that prefix to
be zero.
-/

@[expose] public section

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem eq_zero_of_ann_stabilizes {r c : R} (hr : IsNilpotent r)
    (h : ∀ x : R, x * (r * c) = 0 → x * c = 0) : c = 0 := by
  obtain ⟨d, hd⟩ := hr
  have step (n : ℕ) (x : R) : x * (r ^ n * c) = 0 → x * c = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      apply ih
      have hrw : x * (r ^ n * c) = (x * r ^ n) * c := (mul_assoc _ _ _).symm
      rw [hrw]
      apply h
      simpa only [pow_succ, mul_assoc] using hn
  simpa using step d 1 (by rw [hd, zero_mul, mul_zero])

/-- Armendariz rings with nil Jacobson radical and ACC on left annihilators have right
T-nilpotent Jacobson radical. The nilpotent-insertion step also holds under linear
Armendariz, as recorded by Mazurek (2025), Example 11. -/
@[dart_ring_theorem]
theorem T_101464 : P_155 R ∧ P_89.left R ∧ P_22 R → P_97.right R := by
  rintro ⟨harm, hacc, hnil⟩ f hf
  let p (n : ℕ) := ((List.ofFn (fun i : Fin (n + 1) => f i)).prod).unop
  have hp (n : ℕ) : p (n + 1) = (f (n + 1)).unop * p n := by
    dsimp [p]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton, unop_mul]
    rfl
  let ann (n : ℕ) : Set R := {a | a * p n = 0}
  have hann (n : ℕ) : ∃ X : Set R, ann n = {a : R | ∀ x ∈ X, a * x = 0} :=
    ⟨{p n}, by ext a; simp [ann]⟩
  have hfn (n : ℕ) : IsNilpotent (f n).unop :=
    hnil _ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (hf n))
  have hinc (n : ℕ) : ann n ⊆ ann (n + 1) := by
    intro a ha
    change a * p (n + 1) = 0
    rw [hp, ← mul_assoc]
    exact ArmendarizTwoPrimal.mul_mul_eq_zero_of_P_155 harm ha (hfn (n + 1))
  obtain ⟨n, hn⟩ := hacc ann hann hinc
  refine ⟨n, unop_injective ?_⟩
  change p n = 0
  apply eq_zero_of_ann_stabilizes (hfn (n + 1))
  intro a ha
  apply hn
  change a * p (n + 1) = 0
  rwa [hp]

/-- The opposite-ring form, with right annihilator ACC and left T-nilpotence. -/
theorem T_101464_right : P_155 R ∧ P_89.right R ∧ P_22 R → P_97.left R := by
  rintro ⟨harm, hacc, hnil⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101464 ⟨P_155.symmetric harm, hacc, P_22.symmetric hnil⟩)

end DartLean
