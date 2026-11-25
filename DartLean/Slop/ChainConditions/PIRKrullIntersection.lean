module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Order.OrderIsoNat

@[expose] public section

/-! # Krull intersection for a left principal ideal ring with ACC on principal right ideals

This file proves the Krull intersection property (the mirror of Goldie,
*Non-commutative principal ideal rings*, Arch. Math. 13 (1962), Lemma 3.1, with "ACC on principal
right ideals" in place of "right
Noetherian"): in a left principal ideal ring `R` with ACC on principal right ideals, every
`a : R` has some `v : R` with `(⋂ₙ R aⁿ) (1 - a v) = 0`.

*Proof.* Let `N = ⋂ₙ R aⁿ = R b`.
1. `N a ⊆ N`, and the left-Noetherian chain `R r₁ + ⋯ + R rₖ` (where `b = rₙ aⁿ`) stabilizes, so
   `b ∈ R b a`; hence every element of `N` is `z a` with `z ∈ N`.
2. Choose `b = b₀`, `bₘ = bₘ₊₁ a` with `bₘ ∈ N`; the principal right ideals `bₘ R` increase.
3. The left annihilators `l.ann(aⁿ)` stabilize from some `k₀` on, so `R aⁿ ∩ l.ann(aⁿ) = 0` for
   `n ≥ k₀`.
4. Right ACCP gives `m ≥ k₀` with `bₘ₊₁ = bₘ v`, so `bₘ₊₁ (1 - a v) = 0`.
5. `b = bₘ₊₁ a^(m+1)` and `b a^(m+1) = x b`, so `b - x bₘ₊₁ ∈ N ∩ l.ann(a^(m+1)) = 0`; hence
   `b (1 - a v) = 0` and `N (1 - a v) = 0`.

The corollary `iInf_span_pow_eq_bot_of_isUnit` records the case where `1 - a v` is always a unit
(e.g. `a` in the Jacobson radical), giving `⋂ₙ R aⁿ = 0`. -/

namespace DartLean.PIRKrull

variable {R : Type*} [Ring R]

open MulOpposite

theorem mem_iInf_span_pow {a y : R} :
    y ∈ ⨅ n : ℕ, Ideal.span {a ^ n} ↔ ∀ n : ℕ, ∃ r, y = r * a ^ n := by
  simp only [Submodule.mem_iInf, Ideal.mem_span_singleton']
  exact forall_congr' fun n => ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- If `a R ⊆ R a` then `aⁿ R ⊆ R aⁿ`. -/
theorem pow_mul_eq {a : R} (ha : ∀ r, ∃ s, a * r = s * a) (n : ℕ) (r : R) :
    ∃ s, a ^ n * r = s * a ^ n := by
  induction n generalizing r with
  | zero => exact ⟨r, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ha r
    obtain ⟨t, ht⟩ := ih s
    exact ⟨t, by rw [pow_succ, mul_assoc, hs, ← mul_assoc, ht, mul_assoc]⟩

/-- If `a R ⊆ R a` then `(R a)ⁿ ⊆ R aⁿ`. -/
theorem span_pow_le {a : R} (ha : ∀ r, ∃ s, a * r = s * a) (n : ℕ) :
    Ideal.span {a} ^ n ≤ Ideal.span {a ^ n} := by
  induction n with
  | zero => rw [Submodule.pow_zero, pow_zero, Ideal.span_singleton_one, Ideal.one_eq_top]
  | succ k ih =>
    rw [Submodule.pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 (ih hx)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    obtain ⟨t', ht'⟩ := pow_mul_eq ha k t
    rw [Ideal.mem_span_singleton']
    refine ⟨s * t', ?_⟩
    calc s * t' * a ^ (k + 1) = s * (t' * a ^ k) * a := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = s * (a ^ k * t) * a := by rw [ht']
      _ = s * a ^ k * (t * a) := by simp only [mul_assoc]

/-- `⋂ₙ R aⁿ` is closed under right multiplication by powers of `a`. -/
theorem mul_pow_mem_iInf {a y : R} (hy : y ∈ ⨅ n : ℕ, Ideal.span {a ^ n}) (j : ℕ) :
    y * a ^ j ∈ ⨅ n : ℕ, Ideal.span {a ^ n} := by
  rw [mem_iInf_span_pow] at hy ⊢
  intro m
  obtain ⟨r, hr⟩ := hy m
  exact ⟨r * a ^ j, by rw [hr, mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_comm]⟩

/-- Krull intersection property (mirrored Goldie 1962, Lemma 3.1). -/
theorem exists_mul_one_sub_eq_zero [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) (a : R) :
    ∃ v : R, ∀ y ∈ ⨅ n : ℕ, Ideal.span {a ^ n}, y * (1 - a * v) = 0 := by
  set N : Ideal R := ⨅ n : ℕ, Ideal.span {a ^ n} with hN
  set b := Submodule.IsPrincipal.generator N with hb
  have hbN : b ∈ N := Submodule.IsPrincipal.generator_mem N
  have hmemN : ∀ y, y ∈ N ↔ ∃ s, y = s * b := fun y =>
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator N).trans (by simp [hb])
  /- Step 1: `b ∈ R b a`. -/
  obtain ⟨r, hr⟩ : ∃ r : ℕ → R, ∀ n, b = r n * a ^ n := by
    have := (mem_iInf_span_pow.1 hbN)
    choose r hr using this
    exact ⟨r, hr⟩
  let L : ℕ →o Ideal R :=
    ⟨fun k => Ideal.span (r '' Set.Icc 1 k), fun i j hij =>
      Ideal.span_mono (Set.image_mono (Set.Icc_subset_Icc le_rfl hij))⟩
  obtain ⟨k, hk⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance L
  have hclaim : ∀ x ∈ L k, ∃ t, x * a ^ (k + 1) = t * b * a := by
    intro x hx
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx
    · rintro _ ⟨i, ⟨hi1, hik⟩, rfl⟩
      have hmem : b * a ^ (k - i) ∈ N := mul_pow_mem_iInf hbN _
      obtain ⟨t, ht⟩ := (hmemN _).1 hmem
      refine ⟨t, ?_⟩
      have : k + 1 = i + (k - i) + 1 := by omega
      rw [this, pow_add, pow_add, pow_one, ← mul_assoc, ← mul_assoc, ← hr i, ht]
    · rintro x y _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
      exact ⟨t₁ + t₂, by rw [add_mul, h₁, h₂, add_mul, add_mul]⟩
    · rintro s x _ ⟨t, ht⟩
      exact ⟨s * t, by rw [smul_eq_mul, mul_assoc, ht, mul_assoc, mul_assoc, mul_assoc]⟩
  have hrk : r (k + 1) ∈ L k := by
    rw [hk (k + 1) (Nat.le_succ k)]
    exact Ideal.subset_span ⟨k + 1, ⟨by omega, le_rfl⟩, rfl⟩
  obtain ⟨t₀, ht₀⟩ := hclaim _ hrk
  rw [← hr] at ht₀
  /- Step 2: every element of `N` is `z * a` with `z ∈ N`. -/
  have hdiv : ∀ y, ∃ z, y ∈ N → z ∈ N ∧ y = z * a := by
    intro y
    by_cases hy : y ∈ N
    · obtain ⟨c, rfl⟩ := (hmemN y).1 hy
      refine ⟨c * t₀ * b, fun _ => ⟨(hmemN _).2 ⟨c * t₀, rfl⟩, ?_⟩⟩
      calc c * b = c * (t₀ * b * a) := by rw [← ht₀]
        _ = c * t₀ * b * a := by simp only [mul_assoc]
    · exact ⟨0, fun h => absurd h hy⟩
  choose f hf using hdiv
  let seq : ℕ → R := fun m => f^[m] b
  have hseqN : ∀ m, seq m ∈ N := by
    intro m
    induction m with
    | zero => exact hbN
    | succ m ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact (hf _ ih).1
  have hseq : ∀ m, seq m = seq (m + 1) * a := by
    intro m
    simp only [seq, Function.iterate_succ_apply']
    exact (hf _ (hseqN m)).2
  have hbseq : ∀ m, b = seq m * a ^ m := by
    intro m
    induction m with
    | zero => simp [seq]
    | succ m ih => rw [ih, hseq m, pow_succ', mul_assoc]
  /- Step 3: left annihilators of `aⁿ` stabilize. -/
  let A : ℕ →o Ideal R :=
    ⟨fun n => LinearMap.ker (LinearMap.toSpanSingleton R R (a ^ n)), fun i j hij x hx => by
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hx ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [pow_add, ← mul_assoc, hx, zero_mul]⟩
  obtain ⟨k₀, hk₀⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance A
  have hann : ∀ p, k₀ ≤ p → ∀ z ∈ N, z * a ^ p = 0 → z = 0 := by
    intro p hp z hz hzp
    obtain ⟨w, hw⟩ := mem_iInf_span_pow.1 hz p
    have hw2 : w ∈ A (p + p) := by
      change w ∈ LinearMap.ker _
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [pow_add, ← mul_assoc, ← hw, hzp]
    rw [← hk₀ (p + p) (by omega), hk₀ p hp] at hw2
    have hw3 : w * a ^ p = 0 := hw2
    rw [hw, hw3]
  /- Step 4: right ACCP on `bₘ R`. -/
  let C : ℕ →o {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    ⟨fun m => ⟨Ideal.span {op (seq m)}, ⟨⟨_, rfl⟩⟩⟩, fun i j hij => by
      change Ideal.span _ ≤ Ideal.span _
      induction hij with
      | refl => exact le_rfl
      | step _ ih =>
        refine ih.trans ?_
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
        exact ⟨op a, by rw [← op_mul, ← hseq]⟩⟩
  obtain ⟨M, hM⟩ := hacc.monotone_chain_condition C
  set m := max M k₀
  have hCeq : C (m + 1) = C m := by
    rw [← hM (m + 1) (by omega), hM m (le_max_left _ _)]
  have hmem : op (seq (m + 1)) ∈ (C m).val := by
    rw [← hCeq]; exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have hc' : seq (m + 1) = seq m * c.unop := by
    have := congrArg unop hc
    simpa using this.symm
  refine ⟨c.unop, ?_⟩
  have hkill : seq (m + 1) * (1 - a * c.unop) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hseq, ← hc', sub_self]
  /- Step 5: `b = x bₘ₊₁`. -/
  obtain ⟨x, hx⟩ := (hmemN _).1 (mul_pow_mem_iInf hbN (m + 1))
  have hbx : b = x * seq (m + 1) := by
    have hz : b - x * seq (m + 1) ∈ N :=
      N.sub_mem hbN (N.mul_mem_left x (hseqN _))
    have := hann (m + 1) (by omega) _ hz (by
      rw [sub_mul, hx, mul_assoc, ← hbseq, sub_self])
    exact sub_eq_zero.1 this
  intro y hy
  obtain ⟨s, rfl⟩ := (hmemN y).1 hy
  rw [hbx, mul_assoc, mul_assoc, hkill, mul_zero, mul_zero]

/-- **Krull intersection**: if moreover `1 - a v` is a unit for every `v` (e.g. `a` lies in the
Jacobson radical), then `⋂ₙ R aⁿ = 0`. -/
theorem iInf_span_pow_eq_bot_of_isUnit [IsPrincipalIdealRing R]
    (hacc : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}) {a : R}
    (hu : ∀ v : R, IsUnit (1 - a * v)) : ⨅ n : ℕ, Ideal.span {a ^ n} = (⊥ : Ideal R) := by
  obtain ⟨v, hv⟩ := exists_mul_one_sub_eq_zero hacc a
  refine eq_bot_iff.2 fun y hy => ?_
  have h := hv y hy
  rw [(hu v).mul_left_eq_zero] at h
  exact (Submodule.mem_bot R).2 h

end DartLean.PIRKrull
