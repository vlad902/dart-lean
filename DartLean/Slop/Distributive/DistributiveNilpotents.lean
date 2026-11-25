module

public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.Distributive.PIRDistributive

@[expose] public section

universe u

namespace DartLean

/-! # Nilpotent elements of right distributive left Goldie rings

A. A. Tuganbaev, *Semidistributive Modules and Rings* (Kluwer, 1998), 3.46, 8.30, 8.35(4)–(7),
combined with Lanski's theorem for nil subrings (C. Lanski, *Nil subrings of Goldie rings are
nilpotent*, Canad. J. Math. 21 (1969), 904–907).

* `exists_mul_eq_mul_of_isNilpotent` (Tuganbaev 3.46(1),(3),(5)): in a left distributive ring a
  nilpotent `a` satisfies `S b a ⊆ S b` for every `b`.  The core is a graph argument: if `A a ⊆ N`
  and `N a ⊆ A + N` for left ideals `N, A`, then `N a ⊆ N` (`mul_mem_of_graph`).
  `exists_mul_eq_mul_right` is the right-distributive form `a b ∈ b R`.
* In a right distributive ring the nilpotent elements are closed under sums and products
  (`isNilpotent_add`, `isNilpotent_mul`; Tuganbaev 8.35(4)), and `1 - t r` is a unit for nilpotent
  `t` (`isUnit_one_sub_mul`; nilpotents lie in `J(R)`).
* `exists_list_prod_eq_zero` (Lanski, via Fisher's sequence `FisherNil.exists_fisher`): in a
  left Goldie ring a nil multiplicatively closed set `N` has `N^K = 0` for some `K`.
* For right distributive left Goldie `R`: unit conjugation preserves nilpotence, so
  `x t y t'` is nilpotent for nilpotent `t, t'` (`isNilpotent_mul_mul_mul_mul`); doubling chains
  from a nilpotent element reach `0` (`snil_of_isNilpotent`), so the nilpotent elements form the
  prime radical: `R` is NI (`P_33`) and 2-primal (`P_34`).
* Minimal primes (right distributive, 2-primal): distinct ones are comaximal
  (`exists_add_eq_one_of_isPrime`, Tuganbaev, *Flat modules and distributive rings* (1999),
  1.5(7)), so their right annihilators are independent left ideals; with finite left uniform
  dimension there are finitely many minimal primes as soon as each has a nonzero right
  annihilator (`finite_minimalPrimes_of_rann`).
-/

namespace DistributiveNilpotents

/-! ### Nilpotent elements stabilize principal left ideals (left distributive) -/

section Left

variable {S : Type u} [Ring S]

/-- **Graph lemma** (Tuganbaev 3.46(1) with 3.28(6)).  In a left distributive ring, if left ideals
`N, A` satisfy `A a ⊆ N` and `N a ⊆ A + N`, then `N a ⊆ N`. -/
theorem mul_mem_of_graph (hd : P_104.left S) (a : S) {N A : Ideal S}
    (hA : ∀ x ∈ A, x * a ∈ N) (hN : ∀ n ∈ N, n * a ∈ A ⊔ N) :
    ∀ n ∈ N, n * a ∈ N := by
  let G : Ideal S :=
    { carrier := {g | ∃ n ∈ N, ∃ x ∈ A, n * a - x ∈ N ∧ g = n - x}
      add_mem' := by
        rintro _ _ ⟨n, hn, x, hx, h, rfl⟩ ⟨n', hn', x', hx', h', rfl⟩
        refine ⟨n + n', N.add_mem hn hn', x + x', A.add_mem hx hx', ?_, by abel⟩
        have := N.add_mem h h'
        rwa [add_mul, add_sub_add_comm]
      zero_mem' := ⟨0, N.zero_mem, 0, A.zero_mem, by simp, by simp⟩
      smul_mem' := by
        rintro c _ ⟨n, hn, x, hx, h, rfl⟩
        refine ⟨c * n, N.mul_mem_left c hn, c * x, A.mul_mem_left c hx, ?_, ?_⟩
        · rw [mul_assoc, ← mul_sub]; exact N.mul_mem_left c h
        · simp [smul_eq_mul, mul_sub] }
  intro n hn
  have hle : n ∈ G ⊔ A := by
    obtain ⟨x, hx, n', hn', hsum⟩ := Submodule.mem_sup.mp (hN n hn)
    have hg : n - x ∈ G := ⟨n, hn, x, hx, by rw [← hsum]; simpa using hn', rfl⟩
    simpa using Submodule.add_mem_sup hg hx
  have hmem : n ∈ N ⊓ (G ⊔ A) := Submodule.mem_inf.mpr ⟨hn, hle⟩
  rw [hd] at hmem
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
  rw [add_mul]
  refine N.add_mem ?_ (hA z (Submodule.mem_inf.mp hz).2)
  obtain ⟨hyN, n₁, hn₁, x₁, hx₁, h₁, rfl⟩ := Submodule.mem_inf.mp hy
  have hx₁N : x₁ ∈ N := by
    have := N.sub_mem hn₁ hyN
    rwa [sub_sub_cancel] at this
  have : (n₁ - x₁) * a = (n₁ * a - x₁) + x₁ - x₁ * a := by noncomm_ring
  rw [this]
  exact N.sub_mem (N.add_mem h₁ hx₁N) (hA x₁ hx₁)

/-- Tuganbaev 3.46(3), left-handed: with `M = N + N a`, if `M a ⊆ M` then `N a ⊆ N`. -/
theorem mul_mem_of_sup_stable (hd : P_104.left S) (a : S) (N : Ideal S)
    (hM : ∀ m ∈ N ⊔ Submodule.map (LinearMap.toSpanSingleton S S a) N,
      m * a ∈ N ⊔ Submodule.map (LinearMap.toSpanSingleton S S a) N) :
    ∀ n ∈ N, n * a ∈ N := by
  set M := N ⊔ Submodule.map (LinearMap.toSpanSingleton S S a) N with hMdef
  have hmap : ∀ n ∈ N, n * a ∈ M := fun n hn =>
    Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨n, hn, by simp⟩)
  refine mul_mem_of_graph hd a (A := M ⊓ Submodule.comap (LinearMap.toSpanSingleton S S a) N)
    (fun x hx => by simpa using (Submodule.mem_inf.mp hx).2) ?_
  intro n hn
  obtain ⟨n', hn', w, hw, hsum⟩ := Submodule.mem_sup.mp (hM _ (hmap n hn))
  obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hw
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hsum
  have hA : n * a - t ∈ M ⊓ Submodule.comap (LinearMap.toSpanSingleton S S a) N := by
    refine Submodule.mem_inf.mpr ⟨M.sub_mem (hmap n hn) (Submodule.mem_sup_left ht), ?_⟩
    simp only [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    have : (n * a - t) * a = n' := by rw [sub_mul, ← hsum, add_sub_cancel_right]
    rw [this]; exact hn'
  simpa using Submodule.add_mem_sup hA ht

/-- **Nilpotent elements stabilize principal left ideals** (Tuganbaev 3.46(5)): in a left
distributive ring, `b a ∈ S b` for nilpotent `a`. -/
theorem exists_mul_eq_mul_of_isNilpotent (hd : P_104.left S) {a : S} (ha : IsNilpotent a)
    (b : S) : ∃ s, b * a = s * b := by
  obtain ⟨m, hm⟩ := ha
  let V : ℕ → Ideal S := fun k => Submodule.span S {x | ∃ i < k, x = b * a ^ i}
  have hsup : ∀ k, 1 ≤ k →
      V k ⊔ Submodule.map (LinearMap.toSpanSingleton S S a) (V k) = V (k + 1) := by
    intro k hk
    apply le_antisymm
    · refine sup_le (Submodule.span_mono ?_) ?_
      · rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨i + 1, by omega, by simp [mul_assoc, pow_succ]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      by_cases hik : i < k
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hik, rfl⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine Submodule.mem_sup_right (Submodule.mem_map.mpr
          ⟨b * a ^ j, Submodule.subset_span ⟨j, by omega, rfl⟩, ?_⟩)
        simp [mul_assoc, pow_succ]
  have hstab : ∀ d k, k + d = m + 1 → 1 ≤ k → ∀ x ∈ V k, x * a ∈ V k := by
    intro d
    induction d with
    | zero =>
      intro k hk _ x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, hi, rfl⟩
        by_cases hi' : i + 1 < k
        · exact Submodule.subset_span ⟨i + 1, hi', by rw [mul_assoc, ← pow_succ]⟩
        · have : a ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hm
          rw [mul_assoc, ← pow_succ, this, mul_zero]
          exact Submodule.zero_mem _
      · simp
      · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ r hx
    | succ d ih =>
      intro k hk hk1
      refine mul_mem_of_sup_stable hd a (V k) ?_
      rw [hsup k hk1]
      exact ih (k + 1) (by omega) (by omega)
  have h1 := hstab m 1 (by omega) le_rfl b (Submodule.subset_span ⟨0, by omega, by simp⟩)
  have hle : V 1 ≤ Ideal.span {b} := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain rfl : i = 0 := by omega
    simp
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hle h1)
  exact ⟨s, hs.symm⟩

end Left

/-! ### Right distributive rings -/

variable {R : Type u} [Ring R]

/-- **Nilpotent elements stabilize principal right ideals** (right distributive): `a b ∈ b R`. -/
theorem exists_mul_eq_mul_right (hd : P_104.right R) {a : R} (ha : IsNilpotent a) (b : R) :
    ∃ s, a * b = b * s := by
  have ha' : IsNilpotent (MulOpposite.op a) := by
    obtain ⟨m, hm⟩ := ha
    exact ⟨m, by rw [← MulOpposite.op_pow, hm, MulOpposite.op_zero]⟩
  obtain ⟨s, hs⟩ := exists_mul_eq_mul_of_isNilpotent (S := Rᵐᵒᵖ) hd ha' (MulOpposite.op b)
  refine ⟨s.unop, ?_⟩
  simpa using congrArg MulOpposite.unop hs

theorem exists_pow_mul_eq_mul (hd : P_104.right R) {a : R} (ha : IsNilpotent a) :
    ∀ (k : ℕ) (b : R), ∃ s, a ^ k * b = b * s := by
  intro k
  induction k with
  | zero => intro b; exact ⟨1, by simp⟩
  | succ k ih =>
    intro b
    obtain ⟨s, hs⟩ := ih b
    obtain ⟨s', hs'⟩ := exists_mul_eq_mul_right hd ha (b * s)
    exact ⟨s * s', by rw [pow_succ', mul_assoc, hs, hs', mul_assoc]⟩

/-- Products of nilpotent elements of a right distributive ring are nilpotent. -/
theorem isNilpotent_mul (hd : P_104.right R) {a b : R} (ha : IsNilpotent a)
    (hb : IsNilpotent b) : IsNilpotent (a * b) := by
  obtain ⟨m, hm⟩ := ha
  have key : ∀ i : ℕ, ∃ s, (a * b) ^ i = a ^ i * s := by
    intro i
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := exists_mul_eq_mul_right hd hb (a ^ i * s)
      refine ⟨s * s', ?_⟩
      rw [pow_succ', hs, mul_assoc, hs', pow_succ']
      simp only [mul_assoc]
  obtain ⟨s, hs⟩ := key m
  exact ⟨m, by rw [hs, hm, zero_mul]⟩

/-- Sums of nilpotent elements of a right distributive ring are nilpotent
(Tuganbaev 8.35(4)). -/
theorem isNilpotent_add (hd : P_104.right R) {a b : R} (ha : IsNilpotent a)
    (hb : IsNilpotent b) : IsNilpotent (a + b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  let G : ℕ → Set R := fun k =>
    {x | ∃ i ≤ k, (∃ s, x = a ^ i * s) ∧ ∃ s, x = b ^ (k - i) * s}
  have key : ∀ k, (a + b) ^ k ∈ AddSubgroup.closure (G k) := by
    intro k
    induction k with
    | zero => exact AddSubgroup.subset_closure ⟨0, le_rfl, ⟨1, by simp⟩, ⟨1, by simp⟩⟩
    | succ k ih =>
      have hmap : ∀ c : R, (∀ x ∈ G k, c * x ∈ AddSubgroup.closure (G (k + 1))) →
          c * (a + b) ^ k ∈ AddSubgroup.closure (G (k + 1)) := by
        intro c hc
        exact AddSubgroup.closure_induction
          (p := fun x _ => c * x ∈ AddSubgroup.closure (G (k + 1)))
          (fun x hx => hc x hx) (by simp)
          (fun x y _ _ hx hy => by rw [mul_add]; exact AddSubgroup.add_mem _ hx hy)
          (fun x _ hx => by rw [mul_neg]; exact AddSubgroup.neg_mem _ hx) ih
      rw [pow_succ', add_mul]
      refine AddSubgroup.add_mem _ (hmap a ?_) (hmap b ?_)
      · rintro x ⟨i, hi, ⟨s, rfl⟩, ⟨s', hs'⟩⟩
        obtain ⟨s'', h''⟩ := exists_mul_eq_mul_right hd ⟨m, hm⟩ (b ^ (k - i) * s')
        refine AddSubgroup.subset_closure ⟨i + 1, by omega, ⟨s, by rw [pow_succ', mul_assoc]⟩,
          ⟨s' * s'', ?_⟩⟩
        rw [show k + 1 - (i + 1) = k - i by omega, hs', h'', mul_assoc]
      · rintro x ⟨i, hi, ⟨s, rfl⟩, ⟨s', hs'⟩⟩
        obtain ⟨s'', h''⟩ := exists_mul_eq_mul_right hd ⟨n, hn⟩ (a ^ i * s)
        refine AddSubgroup.subset_closure ⟨i, by omega, ⟨s * s'', by rw [h'', mul_assoc]⟩,
          ⟨s', ?_⟩⟩
        rw [hs', show k + 1 - i = k - i + 1 by omega, pow_succ', mul_assoc]
  have hbot : AddSubgroup.closure (G (m + n)) ≤ ⊥ := by
    rw [AddSubgroup.closure_le]
    rintro x ⟨i, hi, ⟨s, rfl⟩, ⟨s', hs'⟩⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_bot]
    by_cases him : m ≤ i
    · rw [pow_eq_zero_of_le him hm, zero_mul]
    · rw [hs', pow_eq_zero_of_le (by omega) hn, zero_mul]
  exact ⟨m + n, by simpa using hbot (key (m + n))⟩

/-- **Nilpotent elements lie in the Jacobson radical** (right distributive): `1 - t r` is a unit.
`t` maps the right ideal `(1 - t r) R` into itself, so `1 ≡ t r ≡ t² r² ≡ ⋯ ≡ 0` modulo it. -/
theorem isUnit_one_sub_mul (hd : P_104.right R) {t : R} (ht : IsNilpotent t) (r : R) :
    IsUnit (1 - t * r) := by
  obtain ⟨m, hm⟩ := ht
  have hright : ∀ r : R, ∃ v, (1 - t * r) * v = 1 := by
    intro r
    have key : ∀ k : ℕ, ∃ v, 1 - t ^ k * r ^ k = (1 - t * r) * v := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        obtain ⟨s, hs⟩ := exists_pow_mul_eq_mul hd ⟨m, hm⟩ k ((1 - t * r) * r ^ k)
        refine ⟨v + r ^ k * s, ?_⟩
        have e : 1 - t ^ (k + 1) * r ^ (k + 1) =
            (1 - t ^ k * r ^ k) + t ^ k * ((1 - t * r) * r ^ k) := by
          rw [pow_succ, pow_succ']; noncomm_ring
        rw [e, hv, hs, mul_add, mul_assoc]
    obtain ⟨v, hv⟩ := key m
    exact ⟨v, by rw [← hv, hm, zero_mul, sub_zero]⟩
  obtain ⟨v, hv⟩ := hright r
  obtain ⟨v', hv'⟩ := hright (-(r * v))
  have hv_eq : 1 - t * -(r * v) = v := by
    have : v - t * r * v = 1 := by rw [← hv]; noncomm_ring
    rw [← this]; noncomm_ring
  rw [hv_eq] at hv'
  have h1 : 1 - t * r = v' := by
    calc 1 - t * r = (1 - t * r) * (v * v') := by rw [hv', mul_one]
      _ = v' := by rw [← mul_assoc, hv, one_mul]
  exact ⟨⟨1 - t * r, v, hv, by rw [h1]; exact hv'⟩, rfl⟩

/-- `1 - a b` is a unit iff `1 - b a` is (one direction). -/
theorem isUnit_one_sub_mul_comm {a b : R} (h : IsUnit (1 - a * b)) : IsUnit (1 - b * a) := by
  obtain ⟨U, hU⟩ := h
  have h1 : (1 - a * b) * ↑U⁻¹ = 1 := by rw [← hU]; exact U.mul_inv
  have h2 : ↑U⁻¹ * (1 - a * b) = 1 := by rw [← hU]; exact U.inv_mul
  refine ⟨⟨1 - b * a, 1 + b * ↑U⁻¹ * a, ?_, ?_⟩, rfl⟩
  · calc (1 - b * a) * (1 + b * ↑U⁻¹ * a) = 1 - b * a + b * ((1 - a * b) * ↑U⁻¹) * a := by
          noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · calc (1 + b * ↑U⁻¹ * a) * (1 - b * a) = 1 - b * a + b * (↑U⁻¹ * (1 - a * b)) * a := by
          noncomm_ring
      _ = 1 := by rw [h2]; noncomm_ring

/-! ### Lanski's theorem for nil multiplicatively closed sets -/

/-- **Lanski** (C–H Theorem 1.35 for subrings): in a left Goldie ring, a nil multiplicatively
closed set `N` is nilpotent: all products of `K` elements of `N` vanish.  If `N` is not left
T-nilpotent, Fisher's sequence gives an infinite direct sum of left ideals; otherwise the
ascending left annihilators of `Nᵏ` stabilize at some `n` and a nonzero product of `n` elements
would extend to an infinite chain. -/
theorem exists_list_prod_eq_zero (h : P_86.left R) {N : Set R}
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) (hnil : ∀ a ∈ N, IsNilpotent a) :
    ∃ K : ℕ, ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ N) → l.prod = 0 := by
  obtain ⟨hudim, hacc⟩ := h
  by_cases hc : FisherNil.HasChain N 1
  · obtain ⟨a, y, ha, hya, hsucc, hann⟩ := FisherNil.exists_fisher hacc hmul hnil hc
    exact (hudim ⟨fun n => Submodule.span R {a n}, fun n hn => ha n (by simpa using hn),
      FisherNil.iSupIndep_span hya hsucc hann⟩).elim
  let L : ℕ → Set R := fun k =>
    {r | ∀ l : List R, l.length = k → (∀ x ∈ l, x ∈ N) → r * l.prod = 0}
  have hLann : ∀ k, ∃ X : Set R, L k = {a : R | ∀ x ∈ X, a * x = 0} := by
    intro k
    refine ⟨{p | ∃ l : List R, l.length = k ∧ (∀ x ∈ l, x ∈ N) ∧ p = l.prod}, ?_⟩
    ext r
    constructor
    · rintro hr _ ⟨l, hl, hlN, rfl⟩; exact hr l hl hlN
    · intro hr l hl hlN; exact hr _ ⟨l, hl, hlN, rfl⟩
  have hLmono : ∀ k, L k ⊆ L (k + 1) := by
    intro k r hr l hl hlN
    have hl0 : l ≠ [] := by rintro rfl; simp at hl
    rw [← List.dropLast_append_getLast hl0, List.prod_append, ← mul_assoc,
      hr _ (by simp [hl]) (fun x hx => hlN x (List.mem_of_mem_dropLast hx)), zero_mul]
  obtain ⟨n, hn⟩ := (P_89_left_of_wellFoundedGT hacc) L hLann hLmono
  refine ⟨n, fun l hl hlN => ?_⟩
  by_contra hne
  apply hc
  have h1 : (1 : R) ∉ L n := fun h => hne (by simpa using h l hl hlN)
  have step : ∀ y, y ∉ L n → ∃ x, x ∈ N ∧ y * x ∉ L n := by
    intro y hy
    have hy' : y ∉ L (n + 1) := fun h => hy (hn h)
    simp only [L, Set.mem_ofPred_eq, not_forall] at hy'
    obtain ⟨l, hl, hlN, hne⟩ := hy'
    obtain ⟨x, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    refine ⟨x, hlN x List.mem_cons_self, fun h => hne ?_⟩
    rw [List.prod_cons, ← mul_assoc]
    exact h l' (by simpa using hl) (fun z hz => hlN z (List.mem_cons_of_mem _ hz))
  choose! g hgN hg using step
  let z : ℕ → R := fun k => (fun y => y * g y)^[k] 1
  have hz : ∀ k, z k ∉ L n := by
    intro k
    induction k with
    | zero => exact h1
    | succ k ih =>
      change (fun y => y * g y)^[k + 1] 1 ∉ L n
      rw [Function.iterate_succ_apply']
      exact hg _ ih
  have hpp : ∀ k, FisherNil.pp (fun k => g (z k)) k = z k := by
    intro k
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [FisherNil.pp_succ, ih]
      change _ = (fun y => y * g y)^[k + 1] 1
      rw [Function.iterate_succ_apply']
  refine ⟨fun k => g (z k), fun k => hgN _ (hz k), fun k h0 => hz k ?_⟩
  rw [one_mul, hpp] at h0
  intro l _ _
  rw [h0, zero_mul]

/-! ### Right distributive left Goldie rings are 2-primal -/

section Goldie

variable (hd : P_104.right R) (hg : P_86.left R)
include hd hg

/-- The nilpotent elements of a right distributive left Goldie ring form a nilpotent set. -/
theorem exists_nil_prod_eq_zero :
    ∃ K : ℕ, ∀ l : List R, l.length = K → (∀ x ∈ l, IsNilpotent x) → l.prod = 0 :=
  exists_list_prod_eq_zero hg (N := {x | IsNilpotent x})
    (fun _ ha _ hb => isNilpotent_mul hd ha hb) (fun _ ha => ha)

omit hd hg in
theorem list_prod_eq_zero_of_le {K : ℕ}
    (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, IsNilpotent x) → l.prod = 0)
    (l : List R) (hl : K ≤ l.length) (hlN : ∀ x ∈ l, IsNilpotent x) : l.prod = 0 := by
  rw [← List.take_append_drop K l, List.prod_append,
    hK _ (by simp [hl]) (fun x hx => hlN x (List.mem_of_mem_take hx)), zero_mul]

omit hd hg in
theorem isNilpotent_units_conj (w : Rˣ) {t : R} (ht : IsNilpotent t) :
    IsNilpotent ((w : R) * t * ↑w⁻¹) := by
  obtain ⟨m, hm⟩ := ht
  have key : ∀ k : ℕ, ((w : R) * t * ↑w⁻¹) ^ k = (w : R) * t ^ k * ↑w⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
  exact ⟨m, by rw [key, hm, mul_zero, zero_mul]⟩

omit hd hg in
/-- Unit multiples of nilpotents are nilpotent once the nilpotents form a nilpotent set. -/
theorem isNilpotent_units_mul {K : ℕ}
    (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, IsNilpotent x) → l.prod = 0)
    (w : Rˣ) {t : R} (ht : IsNilpotent t) : IsNilpotent ((w : R) * t) := by
  have key : ∀ k : ℕ, ∃ l : List R, l.length = k ∧ (∀ x ∈ l, IsNilpotent x) ∧
      ((w : R) * t) ^ k = l.prod * ↑(w ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨l, hl, hlN, he⟩ := ih
      refine ⟨l ++ [↑(w ^ (k + 1)) * t * ↑(w ^ (k + 1))⁻¹], by simp [hl], ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hlN x hx
        · rw [List.mem_singleton] at hx
          rw [hx]
          exact isNilpotent_units_conj (w ^ (k + 1)) ht
      · rw [pow_succ, he, List.prod_append, List.prod_singleton]
        simp only [mul_assoc, Units.inv_mul, mul_one]
        rw [pow_succ, Units.val_mul]
        simp only [mul_assoc]
  obtain ⟨l, hl, hlN, he⟩ := key K
  exact ⟨K, by rw [he, hK l hl hlN, zero_mul]⟩

/-- `x t y t'` is nilpotent for nilpotent `t, t'` (`1 + x t y` is a unit and unit multiples of
nilpotents are nilpotent). -/
theorem isNilpotent_mul_mul_mul_mul {t t' : R} (ht : IsNilpotent t) (ht' : IsNilpotent t')
    (x y : R) : IsNilpotent (x * t * y * t') := by
  obtain ⟨K, hK⟩ := exists_nil_prod_eq_zero hd hg
  have hu : IsUnit (1 + x * t * y) := by
    have h0 := isUnit_one_sub_mul hd ht (y * -x)
    rw [← mul_assoc] at h0
    have h1 := isUnit_one_sub_mul_comm h0
    convert h1 using 1
    noncomm_ring
  obtain ⟨W, hW⟩ := hu
  have hWt := isNilpotent_units_mul hK W ht'
  rw [hW] at hWt
  have : x * t * y * t' = (1 + x * t * y) * t' + -t' := by noncomm_ring
  rw [this]
  exact isNilpotent_add hd hWt ht'.neg

/-- Doubling chains: `s · l₁ ⋯ lₖ` with `s, lᵢ` nilpotent and `K ≤ 2ⁿ k` is strongly nilpotent
of depth `n`. -/
theorem snil_aux {K : ℕ}
    (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, IsNilpotent x) → l.prod = 0) :
    ∀ (n : ℕ) (s : R), IsNilpotent s → ∀ l : List R, l ≠ [] → (∀ x ∈ l, IsNilpotent x) →
      K ≤ 2 ^ n * l.length → SNil (s * l.prod) n := by
  intro n
  induction n with
  | zero =>
    intro s _ l _ hlN hK'
    change s * l.prod = 0
    rw [list_prod_eq_zero_of_le hK l (by simpa using hK') hlN, mul_zero]
  | succ n ih =>
    intro s hs l hl0 hlN hK' r
    obtain ⟨l₁, y, rfl⟩ : ∃ l₁ y, l = l₁ ++ [y] :=
      ⟨l.dropLast, l.getLast hl0, (List.dropLast_append_getLast hl0).symm⟩
    have hy : IsNilpotent y := hlN y (by simp)
    have hyrs : IsNilpotent (y * r * s) := by
      simpa using isNilpotent_mul_mul_mul_mul hd hg hy hs 1 r
    have e : s * (l₁ ++ [y]).prod * r * (s * (l₁ ++ [y]).prod) =
        s * (l₁ ++ [y * r * s] ++ (l₁ ++ [y])).prod := by
      simp only [List.prod_append, List.prod_singleton, mul_assoc]
    rw [e]
    refine ih s hs _ (by simp) ?_ ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hlN x (List.mem_append_left _ hx)
        · rw [List.mem_singleton.mp hx]; exact hyrs
      · exact hlN x hx
    · simp only [List.length_append, List.length_singleton] at hK' ⊢
      rw [pow_succ] at hK'
      linarith

/-- **Nilpotent elements lie in the prime radical** of a right distributive left Goldie ring
(Tuganbaev 8.35(7) with Lanski). -/
theorem mem_primeRadical_of_isNilpotent {t : R} (ht : IsNilpotent t) : t ∈ primeRadical R := by
  obtain ⟨K, hK⟩ := exists_nil_prod_eq_zero hd hg
  refine mem_primeRadical.mpr fun P hP => mem_of_snil hP (K + 2) t ?_
  intro r r'
  have htrt : IsNilpotent (t * r * t) := by
    simpa using isNilpotent_mul_mul_mul_mul hd hg ht ht 1 r
  have hz : IsNilpotent (r * t * r' * (t * r * t)) :=
    isNilpotent_mul_mul_mul_mul hd hg ht htrt r r'
  have e : t * r * t * r' * (t * r * t) = t * [r * t * r' * (t * r * t)].prod := by
    simp [mul_assoc]
  rw [e]
  refine snil_aux hd hg hK K t ht _ (by simp) (by simpa using hz) ?_
  simpa using Nat.lt_two_pow_self.le

/-- **NI**: the nilpotent elements of a right distributive left Goldie ring form an ideal. -/
theorem P_33_of_P_104_right_of_P_86_left : P_33 R := by
  have hrad : ∀ x, IsNilpotent x ↔ x ∈ primeRadical R := fun x =>
    ⟨mem_primeRadical_of_isNilpotent hd hg, isNilpotent_of_mem_primeRadical⟩
  refine ⟨fun a b ha hb => isNilpotent_add hd ha hb, fun a r ha => ?_, fun a r ha => ?_⟩
  · exact (hrad _).mpr ((primeRadical R).mul_mem_left r a ((hrad a).mp ha))
  · exact (hrad _).mpr ((primeRadical R).mul_mem_right a r ((hrad a).mp ha))

/-- **2-primal**: the minimal primes of a right distributive left Goldie ring are completely
prime. -/
theorem P_34_of_P_104_right_of_P_86_left : P_34 R := by
  have hNI := P_33_of_P_104_right_of_P_86_left hd hg
  exact NITwoPrimal.P_34_of_isNilpotent_nilIdeal hNI
    (FisherNil.isNilpotent_of_goldie hg _ fun _ hx => hx)

end Goldie

/-! ### Minimal primes -/

section MinimalPrimes

/-- **Incomparable completely prime ideals of a right distributive ring are comaximal.**  With
`x ∈ H ∖ K`, `y ∈ K ∖ H` and Stephenson's `α`: `x α ∈ y R ⊆ K` gives `α ∈ K`, and
`y (1 - α) ∈ x R ⊆ H` gives `1 - α ∈ H`. -/
theorem exists_add_eq_one_of_isPrime (hd : P_104.right R) {H K : TwoSidedIdeal R}
    (hH : H.asIdeal.IsPrime) (hK : K.asIdeal.IsPrime) (hHK : ¬ H ≤ K) (hKH : ¬ K ≤ H) :
    ∃ u ∈ K, ∃ v ∈ H, u + v = 1 := by
  obtain ⟨x, hxH, hxK⟩ := IsConcreteLE.not_le_iff_exists.mp hHK
  obtain ⟨y, hyK, hyH⟩ := IsConcreteLE.not_le_iff_exists.mp hKH
  obtain ⟨α, c, d, h1, h2⟩ := PIRDistributive.exists_stephenson_right hd x y
  have hα : α ∈ K := by
    have hxα : x * α ∈ K.asIdeal := TwoSidedIdeal.mem_asIdeal.mpr (h1 ▸ K.mul_mem_right y c hyK)
    rcases hK.mem_or_mem hxα with h | h
    · exact absurd (TwoSidedIdeal.mem_asIdeal.mp h) hxK
    · exact TwoSidedIdeal.mem_asIdeal.mp h
  have hβ : 1 - α ∈ H := by
    have hyβ : y * (1 - α) ∈ H.asIdeal :=
      TwoSidedIdeal.mem_asIdeal.mpr (h2 ▸ H.mul_mem_right x d hxH)
    rcases hH.mem_or_mem hyβ with h | h
    · exact absurd (TwoSidedIdeal.mem_asIdeal.mp h) hyH
    · exact TwoSidedIdeal.mem_asIdeal.mp h
  exact ⟨α, hα, 1 - α, hβ, by abel⟩

/-- **Finitely many minimal primes from nonzero right annihilators.**  In a right distributive
2-primal ring with finite left uniform dimension, if every minimal prime `P` has a nonzero right
annihilator `r(P)`, there are finitely many minimal primes: for distinct minimal primes
`P₀, P₁, …` (completely prime, hence pairwise comaximal), `P_n + ⋂_{m<n} P_m = R`, so the left
ideals `r(Pₙ)` are independent. -/
theorem finite_minimalPrimes_of_rann (hd : P_104.right R) (h85 : P_85.left R) (h34 : P_34 R)
    (hr : ∀ P : TwoSidedIdeal R, Minimal IsPrimeIdeal P → ∃ w : R, w ≠ 0 ∧ ∀ a ∈ P, a * w = 0) :
    {P : TwoSidedIdeal R | Minimal IsPrimeIdeal P}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let p : ℕ → TwoSidedIdeal R := fun n => (e n : TwoSidedIdeal R)
  have hpmin : ∀ n, Minimal IsPrimeIdeal (p n) := fun n => (e n).property
  have hcp : ∀ n, (p n).asIdeal.IsPrime := fun n => h34 _ (hpmin n)
  have hnle : ∀ m n, m ≠ n → ¬ p m ≤ p n := fun m n hmn hle =>
    hmn (e.injective (Subtype.ext (le_antisymm hle ((hpmin n).2 (hpmin m).1 hle))))
  -- `pₙ + ⋂_{m<k} pₘ = R` for `k ≤ n`
  have hcomax : ∀ n k, k ≤ n → ∃ u ∈ p n, ∃ v : R, (∀ m < k, v ∈ p m) ∧ u + v = 1 := by
    intro n k
    induction k with
    | zero => intro _; exact ⟨0, (p n).zero_mem, 1, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu, v, hv, huv⟩ := ih (by omega)
      obtain ⟨u', hu', v', hv', huv'⟩ := exists_add_eq_one_of_isPrime hd (hcp k) (hcp n)
        (hnle k n (by omega)) (hnle n k (by omega))
      refine ⟨u * u' + u * v' + v * u', ?_, v * v', fun m hm => ?_, ?_⟩
      · exact (p n).add_mem ((p n).add_mem ((p n).mul_mem_right _ _ hu)
          ((p n).mul_mem_right _ _ hu)) ((p n).mul_mem_left _ _ hu')
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
        · exact (p m).mul_mem_right _ _ (hv m hm)
        · exact (p m).mul_mem_left _ _ hv'
      · calc u * u' + u * v' + v * u' + v * v' = (u + v) * (u' + v') := by noncomm_ring
          _ = 1 := by rw [huv, huv', one_mul]
  let f : ℕ → Submodule R R := fun n =>
    { carrier := {w | ∀ a ∈ p n, a * w = 0}
      add_mem' := fun hw hw' a ha => by rw [mul_add, hw a ha, hw' a ha, add_zero]
      zero_mem' := fun a _ => mul_zero a
      smul_mem' := fun c w hw a ha => by
        rw [smul_eq_mul, ← mul_assoc, hw _ ((p n).mul_mem_right _ _ ha)] }
  refine h85 ⟨f, fun n hn => ?_, ?_⟩
  · obtain ⟨w, hw0, hw⟩ := hr _ (hpmin n)
    have hwf : w ∈ f n := hw
    rw [hn, Submodule.mem_bot] at hwf
    exact hw0 hwf
  · refine iSupIndep_nat_of_disjoint_sup_range _ fun n => ?_
    rw [Submodule.disjoint_def]
    intro w hw hws
    rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hws
    obtain ⟨μ, hμ⟩ := hws
    obtain ⟨u, hu, v, hv, huv⟩ := hcomax n n le_rfl
    have h1 : u * w = 0 := hw u hu
    have h2 : v * w = 0 := by
      rw [← hμ, Finset.mul_sum]
      refine Finset.sum_eq_zero fun m hm => (μ m).property v (hv m (Finset.mem_range.mp hm))
    calc w = (u + v) * w := by rw [huv, one_mul]
      _ = 0 := by rw [add_mul, h1, h2, add_zero]

end MinimalPrimes

end DistributiveNilpotents

end DartLean
