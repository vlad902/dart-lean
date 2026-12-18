module

public import DartLean.Slop.RingTheorems.T_101933

@[expose] public section

/-! # Left self-injective rings with right T-nilpotent radical

`P_80.left R` with `P_97.right R` is the crossed-side version of the hypotheses of `T_101933`.
Whether it forces `J = J(R)` to be nilpotent in general is not known here. This file proves the
part of the argument that survives the change of side, in the notation of `T_101933`:

* `exists_jacobson_pow_le_base`: `J ^ k ≤ C` for some `k`, i.e. the left annihilators `l(J^n)`
  stabilize. This is the nested-coset (Baire) argument of `T_101933` with the sides of the
  multipliers exchanged, which is possible because every `C n` is a two-sided ideal.
* `isNilpotent_jacobson_of_crossed`: `J` is nilpotent as soon as every element of the right
  annihilator `r(J)` is killed on the right by some power of `J`.
-/

namespace DartLean.SelfInjectiveTNil

open MulOpposite PerfectSelfInjective

variable {R : Type*} [Ring R]

private theorem exists_uniform_level (hsi : P_80.left R)
    (hclosed : ∀ a : R, (∀ n, a ∈ Ring.jacobson R ⊔ filtration R n) →
      a ∈ Ring.jacobson R ⊔ base R)
    (x : R)
    (hpoint : ∀ b ∈ Ring.jacobson R, ∃ n, ∀ y ∈ Ring.jacobson R ^ n, y * b * x ∈ base R) :
    ∃ m n, ∀ b ∈ filtration R m, b ∈ Ring.jacobson R →
      ∀ y ∈ Ring.jacobson R ^ n, y * b * x ∈ base R := by
  classical
  by_contra h
  push Not at h
  let J := Ring.jacobson R
  let State := { p : R × ℕ // p.1 ∈ J }
  have chooseNext (n : ℕ) (p : State) :
      ∃ q : State, p.val.2 + 1 ≤ q.val.2 ∧ q.val.1 - p.val.1 ∈ filtration R p.val.2 ∧
        ∀ z : R, z - q.val.1 ∈ filtration R q.val.2 →
          ∃ y ∈ J ^ n, y * z * x ∉ base R := by
    obtain ⟨u, hu, huJ, y, hy, hne⟩ := h p.val.2 n
    have hex : ∃ b : R, b ∈ J ∧ b - p.val.1 ∈ filtration R p.val.2 ∧
        y * b * x ∉ base R := by
      by_cases hp : y * p.val.1 * x ∈ base R
      · refine ⟨u + p.val.1, add_mem huJ p.property, by simpa using hu, fun hm => hne ?_⟩
        have := sub_mem hm hp
        rwa [mul_add, add_mul, add_sub_cancel_right] at this
      · exact ⟨p.val.1, p.property, by simp, hp⟩
    obtain ⟨b, hbJ, hb, hby⟩ := hex
    obtain ⟨d, hd⟩ : ∃ d, y * b * x ∉ filtration R d := by
      by_contra! hall
      exact hby ((Submodule.mem_iInf _).mpr hall)
    let m := max d (p.val.2 + 1)
    refine ⟨⟨(b, m), hbJ⟩, le_max_right _ _, hb, fun z hz => ⟨y, hy, fun hzy => hd ?_⟩⟩
    have hmem := (filtration R d).mul_mem_right x
      ((filtration R d).mul_mem_left y (filtration_antitone R (le_max_left d _) hz))
    have hzd := base_le_filtration R d hzy
    have := sub_mem hzd hmem
    rwa [mul_sub, sub_mul, sub_sub_cancel] at this
  choose next hgrow hdiff hbad using chooseNext
  let p : ℕ → State := Nat.rec ⟨(0, 0), zero_mem _⟩ next
  let c (n : ℕ) := (p n).val.1
  let d (n : ℕ) := (p n).val.2
  have hdStep (n : ℕ) : d n + 1 ≤ d (n + 1) := hgrow n (p n)
  have hcStep (n : ℕ) : c (n + 1) - c n ∈ filtration R (d n) := hdiff n (p n)
  have hdmono : Monotone d := monotone_nat_of_le_succ fun n => (Nat.le_succ _).trans (hdStep n)
  have hdn (n : ℕ) : n ≤ d n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hdStep n)
  obtain ⟨a, ha⟩ := exists_compatible_representative hsi c
    (fun n => filtration_antitone R (hdn n) (hcStep n))
  have hcTail (n k : ℕ) (hnk : n ≤ k) : c k - c n ∈ filtration R (d n) := by
    induction k, hnk using Nat.le_induction with
    | base => simp
    | succ k hnk ih =>
      rw [← sub_add_sub_cancel (c (k + 1)) (c k) (c n)]
      exact add_mem (filtration_antitone R (hdmono hnk) (hcStep k)) ih
  have haDeep (n : ℕ) : a - c n ∈ filtration R (d n) := by
    let k := max n (d n)
    rw [← sub_add_sub_cancel a (c k) (c n)]
    exact add_mem (filtration_antitone R (le_max_right n (d n)) (ha k))
      (hcTail n k (le_max_left n (d n)))
  have haJC : a ∈ J ⊔ base R := hclosed a fun n =>
    Submodule.mem_sup.mpr ⟨c n, (p n).property, a - c n, ha n, add_sub_cancel _ _⟩
  obtain ⟨j, hj, c₀, hc₀, rfl⟩ := Submodule.mem_sup.mp haJC
  obtain ⟨n, hn⟩ := hpoint j hj
  obtain ⟨y, hy, hne⟩ := hbad n (p n) (j + c₀) (haDeep (n + 1))
  apply hne
  rw [mul_add, add_mul]
  exact add_mem (hn y hy) ((base R).mul_mem_right x ((base R).mul_mem_left y hc₀))

private theorem op_mem_jacobson {b : R} (hb : b ∈ Ring.jacobson R) :
    op b ∈ Ring.jacobson Rᵐᵒᵖ :=
  TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hb

/-- With right T-nilpotent radical, a property failing at `0` has a last element under left
multiplication by the radical. -/
theorem exists_left_mul_step_of_tnil (hT : P_97.right R) {P : R → Prop} (h0 : ¬ P 0) {x : R} (hx : P x) :
    ∃ a, P a ∧ ∀ b ∈ Ring.jacobson R, ¬ P (b * a) := by
  obtain ⟨a, ha, h⟩ := exists_mul_step_of_tnil (R := Rᵐᵒᵖ) (J := Ring.jacobson Rᵐᵒᵖ) hT
    (P := fun z => P z.unop) h0 (x := op x) hx
  exact ⟨a.unop, ha, fun b hb => h (op b) (op_mem_jacobson hb)⟩

/-- Some power of `J` lies in `C = ⋂ C n`, so the left annihilators `l(J^n)` stabilize. -/
theorem exists_jacobson_pow_le_base (hsi : P_80.left R) (hT : P_97.right R) : ∃ k, Ring.jacobson R ^ k ≤ base R := by
  let J := Ring.jacobson R
  have hnil : ∀ a ∈ J, IsNilpotent a := fun a ha => by
    obtain ⟨n, hn⟩ := isNilpotent_of_tnil (R := Rᵐᵒᵖ) (J := Ring.jacobson Rᵐᵒᵖ) hT (op_mem_jacobson ha)
    exact ⟨n, by simpa using congrArg unop hn⟩
  let P (x : R) := ¬ ∃ n, ∀ y ∈ J ^ n, y * x ∈ base R
  by_contra hne
  have h1 : P 1 := fun ⟨n, hn⟩ => hne ⟨n, fun y hy => by simpa using hn y hy⟩
  obtain ⟨x, hx, hs⟩ := exists_left_mul_step_of_tnil hT (P := P)
    (fun h0 => h0 ⟨0, fun y _ => by rw [mul_zero]; exact zero_mem _⟩) h1
  obtain ⟨m, n, hmn⟩ := exists_uniform_level hsi (fun a => mem_sup_base hsi hnil) x (fun b hb => by
    obtain ⟨n, hn⟩ := not_not.mp (hs b hb)
    exact ⟨n, fun y hy => by rw [mul_assoc]; exact hn y hy⟩)
  refine hx ⟨n + (m + 1), fun y hy => ?_⟩
  rw [Ideal.IsTwoSided.pow_add] at hy
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_)
    (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  exact hmn b (pow_le_filtration R m (Ideal.pow_le_pow_right (Nat.le_succ m) hb))
    (Ideal.pow_le_self (Nat.succ_ne_zero m) hb) a ha

/-- If `J ^ k ≤ C`, then every `l(J^m)` is contained in `l(J^k)`. -/
theorem mem_leftLayer_of_pow_le_base {k : ℕ} (hk : Ring.jacobson R ^ k ≤ base R) {m : ℕ} {x : R}
    (hx : x ∈ leftLayer R m) : x ∈ leftLayer R k :=
  fun _ hy => (mem_filtration R).mp (base_le_filtration R m (hk hy)) x hx

/-- Let `R` be left self-injective with right T-nilpotent radical `J`. If every `a` with `J a = 0`
is killed on the right by some power of `J`, then `J` is nilpotent. -/
theorem isNilpotent_jacobson_of_crossed (hsi : P_80.left R) (hT : P_97.right R)
    (hA : ∀ a : R, (∀ j ∈ Ring.jacobson R, j * a = 0) →
      ∃ m, ∀ y ∈ Ring.jacobson R ^ m, a * y = 0) : P_21 R := by
  obtain ⟨k, hk⟩ := exists_jacobson_pow_le_base hsi hT
  have h1 : (1 : R) ∈ leftLayer R k := by
    by_contra h1
    obtain ⟨x, hx, hs⟩ := exists_left_mul_step_of_tnil hT (P := fun x => x ∉ leftLayer R k)
      (fun h0 => h0 (zero_mem _)) h1
    apply hx
    apply mem_leftLayer_of_pow_le_base hk (m := k + k)
    intro y hy
    rw [Ideal.IsTwoSided.pow_add] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_)
      (fun a b ha hb => by rw [mul_add, ha, hb, add_zero])
    obtain ⟨m, hm⟩ := hA (x * a) (fun j hj => by
      rw [← mul_assoc]; exact not_not.mp (hs j hj) a ha)
    rw [← mul_assoc]
    exact mem_leftLayer_of_pow_le_base hk (m := m) (x := x * a) (fun y hy => hm y hy) b hb
  exact ⟨k, eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (by simpa using h1 y hy)⟩

end DartLean.SelfInjectiveTNil
