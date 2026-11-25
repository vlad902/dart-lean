module

public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.NCAdicCompletion.Op
public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

/-! # Nilpotence of a T-nilpotent radical in a complete ideal filtration

A nested-coset argument makes an elementwise power bound uniform. Applied to the
first element outside the union of the finite socle layers, this forces the radical
to be nilpotent. -/

namespace DartLean.PerfectSelfInjective

open MulOpposite

variable {A : Type*} [Ring A]

private theorem exists_mul_step_of_tnil {J : Ideal A}
    (hT : ∀ f : ℕ → A, (∀ i, f i ∈ J) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0)
    {P : A → Prop} (hzero : ¬ P 0) {x : A} (hx : P x) :
    ∃ a, P a ∧ ∀ b ∈ J, ¬ P (a * b) := by
  classical
  by_contra h
  push Not at h
  choose b hbJ hb using fun a : {a // P a} => h a a.property
  let a : ℕ → {a // P a} := Nat.rec ⟨x, hx⟩ fun _ y => ⟨y.val * b y, hb y⟩
  have hstep (n : ℕ) : (a (n + 1)).val = (a n).val * b (a n) := rfl
  obtain ⟨n, hn⟩ := hT (fun n => b (a n)) (fun n => hbJ (a n))
  have hprod (m : ℕ) : (a (m + 1)).val =
      x * (List.ofFn (fun i : Fin (m + 1) => b (a i))).prod := by
    induction m with
    | zero => rw [hstep 0]; simp [a]
    | succ m ih =>
      rw [hstep (m + 1), ih]
      conv_rhs => rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      exact mul_assoc _ _ _
  have ha := (a (n + 1)).property
  rw [hprod, hn, mul_zero] at ha
  exact hzero ha

private theorem exists_uniform_level
    (U : ℕ → Ideal A) [∀ n, (U n).IsTwoSided] (hU : Antitone U)
    (hsep : ∀ a : A, (∀ n, a ∈ U n) → a = 0)
    (hopen : ∃ n, U n ≤ Ring.jacobson A)
    (hcomplete : ∀ c : ℕ → A, (∀ n, c (n + 1) - c n ∈ U n) →
      ∃ a, ∀ n, a - c n ∈ U n)
    (x : A)
    (hpoint : ∀ b ∈ Ring.jacobson A, ∃ n, ∀ y ∈ Ring.jacobson A ^ n, x * b * y = 0) :
    ∃ m n, ∀ b ∈ U m, ∀ y ∈ Ring.jacobson A ^ n, x * b * y = 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨m₀, hm₀⟩ := hopen
  let State := { p : A × ℕ // p.1 ∈ Ring.jacobson A ∧ m₀ ≤ p.2 }
  have chooseNext (n : ℕ) (p : State) :
      ∃ q : State, p.val.2 + 1 ≤ q.val.2 ∧ q.val.1 - p.val.1 ∈ U p.val.2 ∧
        ∀ z : A, z - q.val.1 ∈ U q.val.2 →
          ∃ y ∈ Ring.jacobson A ^ n, x * z * y ≠ 0 := by
    obtain ⟨u, hu, y, hy, hne⟩ := h p.val.2 n
    have huJ := (hU p.property.2).trans hm₀ hu
    have hex : ∃ b : A, b ∈ Ring.jacobson A ∧ b - p.val.1 ∈ U p.val.2 ∧
        x * b * y ≠ 0 := by
      by_cases hp : x * p.val.1 * y = 0
      · refine ⟨u + p.val.1, add_mem huJ p.property.1, by simpa using hu, ?_⟩
        rwa [mul_add, add_mul, hp, add_zero]
      · exact ⟨p.val.1, p.property.1, by simp, hp⟩
    obtain ⟨b, hbJ, hb, hby⟩ := hex
    obtain ⟨d, hd⟩ : ∃ d, x * b * y ∉ U d := by
      by_contra! hall
      exact hby (hsep _ hall)
    let m := max d (p.val.2 + 1)
    refine ⟨⟨(b, m), hbJ, p.property.2.trans (by omega : p.val.2 ≤ m)⟩,
      le_max_right _ _, hb, fun z hz => ⟨y, hy, ?_⟩⟩
    intro hzy
    have hmem := (U d).mul_mem_right y ((U d).mul_mem_left x (hU (le_max_left d _) hz))
    rw [mul_sub, sub_mul, hzy, zero_sub, neg_mem_iff] at hmem
    exact hd hmem
  choose next hgrow hdiff hbad using chooseNext
  let p : ℕ → State := Nat.rec ⟨(0, m₀), zero_mem _, le_rfl⟩ next
  let c (n : ℕ) := (p n).val.1
  let d (n : ℕ) := (p n).val.2
  have hdStep (n : ℕ) : d n + 1 ≤ d (n + 1) := hgrow n (p n)
  have hcStep (n : ℕ) : c (n + 1) - c n ∈ U (d n) := hdiff n (p n)
  have hdmono : Monotone d := monotone_nat_of_le_succ fun n => (Nat.le_succ _).trans (hdStep n)
  have hdn (n : ℕ) : n ≤ d n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hdStep n)
  obtain ⟨a, ha⟩ := hcomplete c (fun n => hU (hdn n) (hcStep n))
  have hcTail (n k : ℕ) (hnk : n ≤ k) : c k - c n ∈ U (d n) := by
    induction k, hnk using Nat.le_induction with
    | base => simp
    | succ k hnk ih =>
      rw [← sub_add_sub_cancel (c (k + 1)) (c k) (c n)]
      exact add_mem (hU (hdmono hnk) (hcStep k)) ih
  have haDeep (n : ℕ) : a - c n ∈ U (d n) := by
    let k := max n (d n)
    rw [← sub_add_sub_cancel a (c k) (c n)]
    exact add_mem (hU (le_max_right n (d n)) (ha k)) (hcTail n k (le_max_left n (d n)))
  have haJ : a ∈ Ring.jacobson A := by simpa [c, d, p] using hm₀ (haDeep 0)
  obtain ⟨n, hn⟩ := hpoint a haJ
  obtain ⟨y, hy, hne⟩ := hbad n (p n) a (haDeep (n + 1))
  exact hne (hn y hy)

private theorem exists_pow_eq_bot_of_complete_left
    (U : ℕ → Ideal A) [∀ n, (U n).IsTwoSided] (hU : Antitone U)
    (hsep : ∀ a : A, (∀ n, a ∈ U n) → a = 0)
    (hpow : ∀ n, Ring.jacobson A ^ n ≤ U n)
    (hopen : ∃ n, U n ≤ Ring.jacobson A)
    (hcomplete : ∀ c : ℕ → A, (∀ n, c (n + 1) - c n ∈ U n) →
      ∃ a, ∀ n, a - c n ∈ U n)
    (hperf : P_82.left A) : ∃ n, Ring.jacobson A ^ n = ⊥ := by
  classical
  by_contra h
  let P (x : A) := ¬ ∃ n, ∀ y ∈ Ring.jacobson A ^ n, x * y = 0
  have h1 : P 1 := by
    rintro ⟨n, hn⟩
    exact h ⟨n, eq_bot_iff.mpr fun y hy => (Submodule.mem_bot A).mpr (by simpa using hn y hy)⟩
  obtain ⟨x, hx, hstep⟩ := exists_mul_step_of_tnil hperf.2 (P := P)
    (fun h0 => h0 ⟨0, fun y _ => zero_mul y⟩) h1
  have hpoint : ∀ b ∈ Ring.jacobson A, ∃ n, ∀ y ∈ Ring.jacobson A ^ n, x * b * y = 0 :=
    fun b hb => not_not.mp (hstep b hb)
  obtain ⟨m, n, hmn⟩ := exists_uniform_level U hU hsep hopen hcomplete x hpoint
  apply hx
  refine ⟨m + n, fun y hy => ?_⟩
  rw [Ideal.IsTwoSided.pow_add] at hy
  exact Submodule.mul_induction_on hy
    (fun a ha b hb => by rw [← mul_assoc]; exact hmn a (hpow m ha) b hb)
    (fun a b ha hb => by rw [mul_add, ha, hb, add_zero])

/-- A radical that is T-nilpotent on either side is nilpotent in a separated complete ideal
filtration in which the radical is open and its powers tend to zero. -/
theorem exists_pow_eq_bot_of_complete
    (U : ℕ → Ideal A) [∀ n, (U n).IsTwoSided] (hU : Antitone U)
    (hsep : ∀ a : A, (∀ n, a ∈ U n) → a = 0)
    (hpow : ∀ n, Ring.jacobson A ^ n ≤ U n)
    (hopen : ∃ n, U n ≤ Ring.jacobson A)
    (hcomplete : ∀ c : ℕ → A, (∀ n, c (n + 1) - c n ∈ U n) →
      ∃ a, ∀ n, a - c n ∈ U n)
    (hperf : P_82.left A ∨ P_82.right A) : ∃ n, Ring.jacobson A ^ n = ⊥ := by
  rcases hperf with h | h
  · exact exists_pow_eq_bot_of_complete_left U hU hsep hpow hopen hcomplete h
  let V (n : ℕ) := NCAdicCompletion.opIdeal (U n)
  have hj : Ring.jacobson Aᵐᵒᵖ = NCAdicCompletion.opIdeal (Ring.jacobson A) := by
    ext x
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff (x := x.unop)
  have hvpow (n : ℕ) : Ring.jacobson Aᵐᵒᵖ ^ n ≤ V n := by
    rw [hj, ← NCAdicCompletion.opIdeal_pow]
    exact fun x hx => hpow n hx
  obtain ⟨n₀, hn₀⟩ := hopen
  have hvopen : ∃ n, V n ≤ Ring.jacobson Aᵐᵒᵖ := by
    rw [hj]
    exact ⟨n₀, fun x hx => hn₀ hx⟩
  have hvcomplete (c : ℕ → Aᵐᵒᵖ) (hc : ∀ n, c (n + 1) - c n ∈ V n) :
      ∃ a, ∀ n, a - c n ∈ V n := by
    obtain ⟨a, ha⟩ := hcomplete (fun n => (c n).unop) fun n => hc n
    exact ⟨op a, ha⟩
  obtain ⟨n, hn⟩ := exists_pow_eq_bot_of_complete_left V
    (fun m n hmn x hx => hU hmn hx)
    (fun x hx => unop_injective (hsep x.unop hx)) hvpow hvopen hvcomplete h
  rw [hj, ← NCAdicCompletion.opIdeal_pow] at hn
  refine ⟨n, eq_bot_iff.mpr fun x hx => ?_⟩
  have hx' : op x ∈ NCAdicCompletion.opIdeal (Ring.jacobson A ^ n) := hx
  rw [hn] at hx'
  exact (Submodule.mem_bot A).mpr (op_injective ((Submodule.mem_bot Aᵐᵒᵖ).mp hx'))

end DartLean.PerfectSelfInjective
