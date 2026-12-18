module

public import DartLean.Slop.PerfectSelfInjective.Completion
public import DartLean.Slop.Injectivity.UtumiUnitRegular
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_97.Def

@[expose] public section

/-! # Left self-injective rings with left T-nilpotent radical have nilpotent radical

"ring is self-injective on the left AND ring has T-nilpotent radical on the left ===> ring has
nilpotent radical".  Here `P_97.left R` says `f 0 * f 1 * ⋯ * f n = 0` eventually for every
sequence `f` in `J = J(R)`.

This removes the semilocal hypothesis from the Baer/Baire argument of the perfect self-injective case. Write
`S n = l(J^n)` (`PerfectSelfInjective.leftLayer`), `C n = r(S n)`
(`PerfectSelfInjective.filtration`) and `C = ⋂ C n` (`PerfectSelfInjective.base`). Everything is
done in `R` itself, measuring "smallness" modulo `C`, so no quotient ring is needed.

1. *Completeness* (`PerfectSelfInjective.Completion`): a sequence with `c (n+1) - c n ∈ C n` has a limit `a` with
   `a - c n ∈ C n`, by Baer's criterion on the left ideal `⋃ S n`.
2. *Closedness of `J` modulo `C`*: `⋂ₙ (J + C n) ⊆ J + C`. Given such `x`, Utumi's theorem makes
   `R/J` von Neumann regular, so `x̄ = x̄ȳx̄` and `ē = x̄ȳ` is idempotent. Since `J` is nil it lifts
   to an idempotent `e`. For each `n`, `ē` is the image of some `v ∈ C n`, and the unit
   `1 - e(e - v)` gives `e = e v u ∈ C n`. Hence `e ∈ C` and `x = (x - e x) + e x ∈ J + C`.
3. *Nested cosets (Baire)*: if `x * b * J^(n_b) ⊆ C` for every `b ∈ J`, then a uniform `m, n`
   with `x * (C m ∩ J) * J^n ⊆ C` exist; otherwise a Cauchy sequence in `J` converges to a point
   of `J + C` (by 2.) that violates its own bound. Left T-nilpotence applied to the right module
   `R / {x | ∃ n, x J^n ⊆ C}` then yields `J^k ⊆ C` for some `k`.
4. *Return*: `J^k ⊆ C ⊆ C (k+1)` forces `S (k+1) = S k`, and left T-nilpotence applied to
   `R / S k` forces `S k = R`, i.e. `J^k = 0`.

No published source is known for this form: the nilpotence results of Nicholson–Yousif,
*Quasi-Frobenius Rings*, Goodearl, *Ring Theory: Nonsingular Rings and Modules*,
Dung–Huynh–Smith–Wisbauer, *Extending Modules*, and Anderson–Fuller all assume a chain condition
on annihilators.  The argument is this project's own.  The right self-injective, left
T-nilpotent variant (equivalently, left self-injective with right T-nilpotence) appears open.
-/

namespace DartLean

open MulOpposite PerfectSelfInjective

namespace SelfInjectiveTNil

variable {R : Type*} [Ring R]

/-- Over a T-nilpotent ideal `J`, a property failing at `0` has a last element under right
multiplication by `J`. -/
theorem exists_mul_step_of_tnil {J : Ideal R}
    (hT : ∀ f : ℕ → R, (∀ i, f i ∈ J) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0)
    {P : R → Prop} (hzero : ¬ P 0) {x : R} (hx : P x) :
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

/-- A T-nilpotent ideal is nil. -/
theorem isNilpotent_of_tnil {J : Ideal R}
    (hT : ∀ f : ℕ → R, (∀ i, f i ∈ J) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0)
    {a : R} (ha : a ∈ J) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := hT (fun _ => a) (fun _ => ha)
  refine ⟨n + 1, ?_⟩
  rw [List.ofFn_const, List.prod_replicate] at hn
  exact hn

/-- **Closedness of the radical** modulo the annihilator filtration: in a left self-injective
ring with nil radical, `⋂ₙ (J + C n) ⊆ J + C`. -/
theorem mem_sup_base (hsi : P_80.left R)
    (hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a) {x : R}
    (hx : ∀ n, x ∈ Ring.jacobson R ⊔ filtration R n) : x ∈ Ring.jacobson R ⊔ base R := by
  let J := Ring.jacobson R
  let π := Ideal.Quotient.mk J
  have hreg := UtumiUnitRegular.isVonNeumannRegular_quotient_jacobson (R := R) hsi
  obtain ⟨y', hy'⟩ := hreg (π x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  let b := π x * π y
  have hb : IsIdempotentElem b := by
    change π x * π y * (π x * π y) = π x * π y
    rw [← mul_assoc, ← hy']
  obtain ⟨e, he, heπ⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π
    (fun z hz => hnil z (Ideal.Quotient.eq_zero_iff_mem.mp hz)) b
    (Ideal.Quotient.mk_surjective b) hb
  have heC : e ∈ base R := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    obtain ⟨j, hj, v, hv, hjv⟩ := Submodule.mem_sup.mp (hx n)
    have hvπ : π (v * y) = b := by
      have : π v = π x := by
        rw [← hjv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
      rw [map_mul, this]
    have hej : e - v * y ∈ J := Ideal.Quotient.eq.mp (heπ.trans hvπ.symm)
    obtain ⟨u, hu⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
      (J.mul_mem_left e hej)).exists_right_inv
    have heu : e * (1 - e * (e - v * y)) = e * (v * y) := by
      rw [mul_sub, mul_one, ← mul_assoc, he.eq, mul_sub, he.eq, sub_sub_cancel]
    have hm := (filtration R n).mul_mem_right u
      ((filtration R n).mul_mem_left e ((filtration R n).mul_mem_right y hv))
    rwa [← heu, mul_assoc, hu, mul_one] at hm
  have hxe : x - e * x ∈ J := by
    apply Ideal.Quotient.eq.mp
    rw [map_mul, heπ]
    exact hy'
  exact Submodule.mem_sup.mpr ⟨x - e * x, hxe, e * x, (base R).mul_mem_right x heC,
    sub_add_cancel _ _⟩

/-- The nested-coset (Baire) step: pointwise bounds modulo `C` along the radical become uniform
on a neighbourhood `C m ∩ J`. -/
private theorem exists_uniform_level (hsi : P_80.left R)
    (hclosed : ∀ a : R, (∀ n, a ∈ Ring.jacobson R ⊔ filtration R n) →
      a ∈ Ring.jacobson R ⊔ base R)
    (x : R)
    (hpoint : ∀ b ∈ Ring.jacobson R, ∃ n, ∀ y ∈ Ring.jacobson R ^ n, x * b * y ∈ base R) :
    ∃ m n, ∀ b ∈ filtration R m, b ∈ Ring.jacobson R →
      ∀ y ∈ Ring.jacobson R ^ n, x * b * y ∈ base R := by
  classical
  by_contra h
  push Not at h
  let J := Ring.jacobson R
  let State := { p : R × ℕ // p.1 ∈ J }
  have chooseNext (n : ℕ) (p : State) :
      ∃ q : State, p.val.2 + 1 ≤ q.val.2 ∧ q.val.1 - p.val.1 ∈ filtration R p.val.2 ∧
        ∀ z : R, z - q.val.1 ∈ filtration R q.val.2 →
          ∃ y ∈ J ^ n, x * z * y ∉ base R := by
    obtain ⟨u, hu, huJ, y, hy, hne⟩ := h p.val.2 n
    have hex : ∃ b : R, b ∈ J ∧ b - p.val.1 ∈ filtration R p.val.2 ∧
        x * b * y ∉ base R := by
      by_cases hp : x * p.val.1 * y ∈ base R
      · refine ⟨u + p.val.1, add_mem huJ p.property, by simpa using hu, fun hm => hne ?_⟩
        have := sub_mem hm hp
        rwa [mul_add, add_mul, add_sub_cancel_right] at this
      · exact ⟨p.val.1, p.property, by simp, hp⟩
    obtain ⟨b, hbJ, hb, hby⟩ := hex
    obtain ⟨d, hd⟩ : ∃ d, x * b * y ∉ filtration R d := by
      by_contra! hall
      exact hby ((Submodule.mem_iInf _).mpr hall)
    let m := max d (p.val.2 + 1)
    refine ⟨⟨(b, m), hbJ⟩, le_max_right _ _, hb, fun z hz => ⟨y, hy, fun hzy => hd ?_⟩⟩
    have hmem := (filtration R d).mul_mem_right y
      ((filtration R d).mul_mem_left x (filtration_antitone R (le_max_left d _) hz))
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
  exact add_mem (hn y hy) ((base R).mul_mem_right y ((base R).mul_mem_left x hc₀))

private theorem mul_mem_of_mul_mem {I : Ideal R} {x : R} {m n : ℕ}
    (h : ∀ a ∈ Ring.jacobson R ^ m, ∀ b ∈ Ring.jacobson R ^ n, x * a * b ∈ I) :
    ∀ y ∈ Ring.jacobson R ^ (m + n), x * y ∈ I := by
  intro y hy
  rw [Ideal.IsTwoSided.pow_add] at hy
  exact Submodule.mul_induction_on hy (fun a ha b hb => by rw [← mul_assoc]; exact h a ha b hb)
    (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)

/-- A left self-injective ring whose radical is left T-nilpotent has nilpotent radical. -/
theorem isNilpotent_jacobson (hsi : P_80.left R) (hT : P_97.left R) :
    IsNilpotent (Ring.jacobson R) := by
  classical
  let J := Ring.jacobson R
  have hT' : ∀ f : ℕ → R, (∀ i, f i ∈ J) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0 := hT
  have hclosed := fun a => mem_sup_base hsi (fun z hz => isNilpotent_of_tnil hT' hz) (x := a)
  -- Step 3: some power of `J` lies in `C`.
  obtain ⟨k, hk⟩ : ∃ k, J ^ k ≤ base R := by
    let P (x : R) := ¬ ∃ n, ∀ y ∈ J ^ n, x * y ∈ base R
    by_contra hne
    have h1 : P 1 := fun ⟨n, hn⟩ => hne ⟨n, fun y hy => by simpa using hn y hy⟩
    obtain ⟨x, hx, hstep⟩ := exists_mul_step_of_tnil hT' (P := P)
      (fun h0 => h0 ⟨0, fun y _ => by rw [zero_mul]; exact zero_mem _⟩) h1
    obtain ⟨m, n, hmn⟩ := exists_uniform_level hsi hclosed x
      (fun b hb => not_not.mp (hstep b hb))
    exact hx ⟨(m + 1) + n, mul_mem_of_mul_mem fun a ha b hb =>
      hmn a (pow_le_filtration R m (Ideal.pow_le_pow_right (Nat.le_succ m) ha))
        (Ideal.pow_le_self (Nat.succ_ne_zero m) ha) b hb⟩
  -- Step 4: the layer `l(J^k)` is everything.
  have hstab (x : R) (hx : x ∈ leftLayer R (k + 1)) : x ∈ leftLayer R k :=
    fun y hy => (mem_filtration R).mp (base_le_filtration R (k + 1) (hk hy)) x hx
  have h1 : (1 : R) ∈ leftLayer R k := by
    by_contra h1
    obtain ⟨x, hx, hstep⟩ := exists_mul_step_of_tnil hT' (P := fun x => x ∉ leftLayer R k)
      (fun h0 => h0 (zero_mem _)) h1
    apply hx
    apply hstab
    have h := mul_mem_of_mul_mem (I := ⊥) (m := 1) (n := k) (x := x) fun a ha b hb => by
      rw [Submodule.pow_one] at ha
      exact (Submodule.mem_bot R).mpr (not_not.mp (hstep a ha) b hb)
    rw [Nat.add_comm] at h
    exact fun y hy => (Submodule.mem_bot R).mp (h y hy)
  exact ⟨k, eq_bot_iff.mpr fun y hy => (Submodule.mem_bot R).mpr (by simpa using h1 y hy)⟩

end SelfInjectiveTNil

/-- A left self-injective ring with left T-nilpotent radical has nilpotent radical. -/
@[dart_ring_theorem]
theorem T_101933 {R : Type*} [Ring R] : P_80.left R ∧ P_97.left R → P_21 R :=
  fun ⟨hsi, hT⟩ => SelfInjectiveTNil.isNilpotent_jacobson hsi hT

/-- Mirror of `T_101933`: a right self-injective ring with right T-nilpotent radical has
nilpotent radical. -/
theorem T_101933_right {R : Type*} [Ring R] : P_80.right R ∧ P_97.right R → P_21 R :=
  fun ⟨hsi, hT⟩ => (SymmetricRingProperty.symmetric_iff R P_21).mpr (T_101933 (R := Rᵐᵒᵖ)
    ⟨hsi, hT⟩)

end DartLean
