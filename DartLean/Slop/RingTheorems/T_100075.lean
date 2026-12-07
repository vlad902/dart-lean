module

public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingTheorems.T_100004

@[expose] public section

universe u

namespace DartLean

/-! # `T_100075` — T-nilpotent radical with ACC on annihilators is nilpotent

**Citation** (`T_100075/CITE.yaml`): T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM 131, Springer (2001), Exercise 24.8, p. 359: a right perfect ring with ACC on right
annihilators of ideals has nilpotent `J(R)`, hence is semiprimary.

**Generalization over the entry.**  The entry is `P_82.right ∧ P_89.right ⟹ P_20` (right perfect ∧
ACC on right annihilators ⟹ semiprimary); it is proved as `T_100075_semiprimary`.  The proof never
uses that `R ⧸ J(R)` is semisimple — only T-nilpotence of `J(R)` and stabilisation of the chain
of annihilators `ann(Jⁿ)` — so the row recorded in `LOG.yaml` and proved as `T_100075` is
`P_97.right ∧ P_89.right ⟹ P_21` (right T-nilpotent radical ∧ ACC on right annihilators ⟹
nilpotent radical).  This goes beyond the source, which assumes perfectness; the entry is
recovered in DaRT from `82 ⟹ 24 ∧ 97` and `21 ∧ 24 ⟹ 20`.  (Lam's hypothesis "ACC on
annihilators of ideals" is weaker than `P_89`; DaRT has no property for it.)

Proof (left-handed): ACC gives `N` with `l(J^{N+2}) ⊆ l(J^{N+1})`; this propagates to
`l(J^{N+1+k}) ⊆ l(J^{N+1})` for all `k`, so `A = J^{N+1}` has `l(A·A) ⊆ l(A)`, and
`T_100004Aux.eq_bot_of_leftAnn_mul_self` turns T-nilpotence into `A = 0`. -/

namespace T_100075Aux

variable {R : Type u} [Ring R]

/-- If `l(J^{N+2}) ⊆ l(J^{N+1})` for a two-sided ideal `J`, then `l(J^{N+1+k}) ⊆ l(J^{N+1})` for
every `k`. -/
theorem leftAnn_pow_stable {J : Ideal R} [J.IsTwoSided] {N : ℕ}
    (hN : ∀ x : R, (∀ y ∈ J ^ (N + 2), x * y = 0) → ∀ y ∈ J ^ (N + 1), x * y = 0) (k : ℕ) :
    ∀ x : R, (∀ y ∈ J ^ (N + 1 + k), x * y = 0) → ∀ y ∈ J ^ (N + 1), x * y = 0 := by
  -- one step at every level
  have hstep : ∀ k : ℕ, ∀ x : R,
      (∀ y ∈ J ^ (N + 2 + k), x * y = 0) → ∀ y ∈ J ^ (N + 1 + k), x * y = 0 := by
    intro k
    induction k with
    | zero => exact hN
    | succ k ih =>
      intro x hx y hy
      rw [show N + 1 + (k + 1) = (N + 1 + k) + 1 by omega, Ideal.IsTwoSided.pow_succ] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro j hj z hz
        rw [← mul_assoc]
        refine ih (x * j) (fun w hw => ?_) z hz
        rw [mul_assoc]
        refine hx _ ?_
        rw [show N + 2 + (k + 1) = (N + 2 + k) + 1 by omega, Ideal.IsTwoSided.pow_succ]
        exact Submodule.mul_mem_mul hj hw
      · intro u v hu hv
        rw [mul_add, hu, hv, add_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    exact ih x (hstep k x (by rwa [show N + 2 + k = N + 1 + (k + 1) by omega]))

/-- **Left-handed core of `T_100075`**: left T-nilpotent radical ∧ ACC on left annihilators ⟹
nilpotent radical. -/
theorem isNilpotent_jacobson (hT : P_97.left R) (hacc : P_89.left R) :
    IsNilpotent (Ring.jacobson R) := by
  set J : Ideal R := Ring.jacobson R with hJ
  obtain ⟨N, hN⟩ := hacc (fun n => {a : R | ∀ y ∈ (J ^ (n + 1) : Ideal R), a * y = 0})
    (fun n => ⟨(J ^ (n + 1) : Ideal R), rfl⟩)
    (fun n a ha y hy => ha y (Ideal.pow_le_pow_right (by omega) hy))
  have hall := leftAnn_pow_stable (J := J) (N := N) (fun x hx => hN hx)
  refine ⟨N + 1, ?_⟩
  have hbot : (J ^ (N + 1) : Ideal R) = ⊥ := by
    refine T_100004Aux.eq_bot_of_leftAnn_mul_self (isLeftTNilpotent_iff_old.mpr hT) (A := J ^ (N + 1))
      (Ideal.pow_le_self (Nat.succ_ne_zero N)) fun x hx => ?_
    refine hall (N + 1) x fun y hy => hx y ?_
    rwa [← Ideal.IsTwoSided.pow_add]
  rw [Submodule.zero_eq_bot]
  exact hbot

end T_100075Aux

variable {R : Type u} [Ring R]

/-- Mirror of `T_100075` (left-handed form). -/
theorem T_100075_left : P_97.left R ∧ P_89.left R → P_21 R :=
  fun ⟨hT, hacc⟩ => T_100075Aux.isNilpotent_jacobson hT hacc

/-- **T_100075, generalized** (DaRT side codes `3, 3 ⟹ 0`): *right T-nilpotent radical ∧ ACC on right
annihilators ⟹ nilpotent radical*. -/
@[dart_ring_theorem]
theorem T_100075 : P_97.right R ∧ P_89.right R → P_21 R :=
  fun h => (P_21.symmetric_iff R).mpr (T_100075_left (R := Rᵐᵒᵖ) h)

/-- Left-handed form of the entry: left perfect ∧ ACC on left annihilators ⟹ semiprimary. -/
theorem T_100075_semiprimary_left : P_82.left R ∧ P_89.left R → P_20 R := by
  rintro ⟨⟨hart, hT⟩, hacc⟩
  change IsArtinianRing (R ⧸ Ring.jacobson R) at hart
  change IsSemiprimaryRing R
  exact
    { isSemisimpleRing :=
        IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
      isNilpotent := T_100075_left ⟨hT, hacc⟩ }

/-- **T_100075 exactly as proposed** (Lam, *First Course* Ex. 24.8): *right perfect ∧ ACC on right
annihilators ⟹ semiprimary*. -/
theorem T_100075_semiprimary : P_82.right R ∧ P_89.right R → P_20 R :=
  fun h => (P_20.symmetric_iff R).mpr (T_100075_semiprimary_left (R := Rᵐᵒᵖ) h)

end DartLean
