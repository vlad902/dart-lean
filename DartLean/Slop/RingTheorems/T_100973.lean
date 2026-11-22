module

public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.Duo.DuoINLocal


@[expose] public section

universe u

namespace DartLean

/-! # `T_100973` — duo (left) ∧ top regular ∧ T-nilpotent radical (right) ⟹ T-nilpotent radical (left)

Own argument.
Conventions: `P_97.left` asks every sequence `(aᵢ)` in `J = J(R)` to have some
`a₀ a₁ ⋯ aₙ = 0` (index order); `P_97.right` asks for some `aₙ ⋯ a₁ a₀ = 0` (reversed).

1. *Left duo* (`P_84`: every left ideal is two-sided) gives `x R ⊆ R x`: for all `x y` there is
   `z` with `x y = z x` (`DartLean.DuoIN.duoL`).
2. *`J` is nil*: apply `P_97.right` to a constant sequence.
3. *Top regular + left duo*: for every `r` and `k` there is `w` with `r - w rᵏ⁺¹ ∈ J`.  Indeed
   `r - r y r ∈ J` for some `y`, and `r y = z r` by step 1, so `r - z r² ∈ J`; iterate.
4. *Key lemma* (`DuoTN.exists_mem_jacobson_mul_eq`): for `x ∈ R` and `j ∈ J` there is `c ∈ J` with
   `x j = c x`.  Write `x j = r x` (step 1); then `rᵏ x = x jᵏ` for all `k`, so `rᵏ⁺¹ x = 0`
   once `jᵏ⁺¹ = 0` (step 2).  With `w` from step 3, `x j = r x = (r - w rᵏ⁺¹) x`, and
   `c := r - w rᵏ⁺¹ ∈ J`.
5. Given a sequence `(aᵢ)` in `J`, let `Pₙ = a₀ ⋯ aₙ`.  By step 4 choose `cₙ₊₁ ∈ J` with
   `Pₙ aₙ₊₁ = cₙ₊₁ Pₙ`, so `Pₙ = cₙ ⋯ c₁ a₀`.  Applying `P_97.right` to `(a₀, c₁, c₂, …)` gives
   `Pₙ = 0` for some `n`.

Strengthening: try_rule also reports `2:84 ∧ 3:97 ⟹ 2:97` (without top regular) as NEW and
clash-free, but the argument above uses `R ⧸ J` regular in step 3 and we have no proof without it.
-/

open MulOpposite

namespace DuoTN

variable {R : Type u} [Ring R]

/-- Right T-nilpotence of `J` makes `J` nil (constant sequences). -/
theorem isNilpotent_of_P_97_right (h97 : P_97.right R) {j : R} (hj : j ∈ Ring.jacobson R) :
    ∃ n : ℕ, j ^ (n + 1) = 0 := by
  obtain ⟨n, hn⟩ := h97 (fun _ => op j)
    (fun _ => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj)
  refine ⟨n, op_injective ?_⟩
  rw [op_pow, op_zero, ← hn, List.ofFn_const, List.prod_replicate]

/-- Top regular + left duo: `r - w rᵏ⁺¹ ∈ J` for some `w`. -/
theorem exists_sub_mul_pow_mem_jacobson (hduo : P_84.left R) (htop : P_31 R) (r : R) (k : ℕ) :
    ∃ w : R, r - w * r ^ (k + 1) ∈ Ring.jacobson R := by
  obtain ⟨y', hy'⟩ := htop (Ideal.Quotient.mk _ r)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have h1 : r - r * y * r ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq]
    simpa [map_mul] using hy'
  obtain ⟨z, hz⟩ := DartLean.DuoIN.duoL hduo r y
  rw [hz] at h1
  refine ⟨z ^ k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have : r - z ^ (k + 1) * r ^ (k + 1 + 1) =
        (r - z * r * r) + z * (r - z ^ k * r ^ (k + 1)) * r := by
      rw [pow_succ' z k, pow_succ r (k + 1)]
      noncomm_ring
    rw [this]
    exact (Ring.jacobson R).add_mem h1
      ((Ring.jacobson R).mul_mem_right r ((Ring.jacobson R).mul_mem_left z ih))

/-- **Key lemma.**  In a left duo, top regular ring with nil Jacobson radical, `x J ⊆ J x`. -/
theorem exists_mem_jacobson_mul_eq (hduo : P_84.left R) (htop : P_31 R) (h97 : P_97.right R)
    (x : R) {j : R} (hj : j ∈ Ring.jacobson R) :
    ∃ c ∈ Ring.jacobson R, x * j = c * x := by
  obtain ⟨r, hr⟩ := DartLean.DuoIN.duoL hduo x j
  obtain ⟨n, hn⟩ := isNilpotent_of_P_97_right h97 hj
  have hpow : ∀ k : ℕ, r ^ k * x = x * j ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← hr, mul_assoc, ← pow_succ']
  obtain ⟨w, hw⟩ := exists_sub_mul_pow_mem_jacobson hduo htop r n
  refine ⟨r - w * r ^ (n + 1), hw, ?_⟩
  rw [sub_mul, mul_assoc, hpow, hn, mul_zero, mul_zero, sub_zero, hr]

end DuoTN

variable {R : Type u} [Ring R]

/-- **T_100973** (side codes `2:84 ∧ 0:31 ∧ 3:97 ⟹ 2:97`): *left duo ∧ top regular ∧ right
T-nilpotent Jacobson radical ⟹ left T-nilpotent Jacobson radical.* -/
@[dart_ring_theorem]
theorem T_100973 : P_84.left R ∧ P_31 R ∧ P_97.right R → P_97.left R := by
  rintro ⟨hduo, htop, h97⟩ f hf
  choose c hcJ hc using fun (x : R) (i : ℕ) =>
    DuoTN.exists_mem_jacobson_mul_eq hduo htop h97 x (hf i)
  let P : ℕ → R := fun n => (List.ofFn (fun i : Fin (n + 1) => f i)).prod
  let g : ℕ → R := fun n => Nat.casesOn n (f 0) (fun m => c (P m) (m + 1))
  have hgJ : ∀ i, g i ∈ Ring.jacobson R := by
    intro i
    cases i with
    | zero => exact hf 0
    | succ m => exact hcJ _ _
  have hP : ∀ n, P n = (List.ofFn (fun i : Fin (n + 1) => g i)).reverse.prod := by
    intro n
    induction n with
    | zero => simp [P, g]
    | succ n ih =>
      have hPs : P (n + 1) = P n * f (n + 1) := by
        simp only [P]
        rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
        simp
      calc P (n + 1) = c (P n) (n + 1) * P n := by rw [hPs, hc]
        _ = g (n + 1) * (List.ofFn (fun i : Fin (n + 1) => g i)).reverse.prod := by
          rw [← ih]
        _ = _ := by
          rw [List.ofFn_succ_last (n := n + 1), List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.prod_cons]
          simp only [Fin.val_last, Fin.val_castSucc]
  obtain ⟨n, hn⟩ := h97 (fun i => op (g i))
    (fun i => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hgJ i))
  refine ⟨n, ?_⟩
  change P n = 0
  rw [hP n]
  apply op_injective
  rw [op_zero, ← hn, op_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn]
  rfl

/-- Mirror of **T_100973** (`3:84 ∧ 0:31 ∧ 2:97 ⟹ 3:97`), by applying `T_100973` to `Rᵐᵒᵖ`. -/
theorem T_100973_mirror : P_84.right R ∧ P_31 R ∧ P_97.left R → P_97.right R :=
  fun ⟨hduo, htop, h97⟩ =>
    (RingProperty.right_iff_left_op R).mpr
      (T_100973 ⟨hduo, P_31.symmetric htop, (RingProperty.left_iff_right_op R).mp h97⟩)

end DartLean
