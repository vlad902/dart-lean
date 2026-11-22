module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

namespace DartLean

open Filter

/-!
# Infinite Krull dimension from a family of order functions

A purely algebraic criterion for `ringKrullDim R = ⊤`, abstracted from the classical proof that
the ring of entire functions has infinite Krull dimension (Henriksen, *On the prime ideals of the
ring of entire functions*, Pacific J. Math. 3 (1953), 711–720).

The input is a family of "order functions" `v x : ℕ → ℕ∞` — one value `v x n` for each index
`n : ℕ` — which behaves like a valuation in each coordinate (`v 0 = ⊤`, `v 1 = 0`,
`v (xy) = v x + v y`, `v (x + y) ≥ min`), together with a surjectivity-style hypothesis: for every
`k` there is an element whose order profile is exactly `n ↦ n ^ k`.

Fixing a free ultrafilter `U` on `ℕ` (`Filter.hyperfilter ℕ`), the sets

  `orderDom v k = {x | ∀ m, {n | m * n ^ k ≤ v x n} ∈ U}`

("`v x` dominates every constant multiple of `n ↦ n ^ k`, `U`-almost everywhere") form a strictly
decreasing chain of prime ideals `⋯ ⊊ orderDom v 3 ⊊ orderDom v 2 ⊊ orderDom v 1`, whence the
Krull dimension is `⊤`.

Exports:
* `ringKrullDim_eq_top_of_strictAnti` — the order-theoretic endgame (a strictly decreasing
  `ℕ`-indexed chain of primes forces `ringKrullDim = ⊤`); reusable on its own.
* `orderDom`, `orderIdeal`, `mem_orderIdeal`, `orderIdeal_isPrime`, `orderIdeal_succ_lt`.
* `ringKrullDim_eq_top_of_orderValuation` — the headline criterion.
-/

/-! ## The order-theoretic endgame -/

/-- **A strictly decreasing `ℕ`-indexed chain of primes forces infinite Krull dimension.**
For each `N` the initial segment `P N < ⋯ < P 0` (read in increasing order) is an `LTSeries` of
length `N` in `PrimeSpectrum R`. -/
theorem ringKrullDim_eq_top_of_strictAnti {R : Type*} [CommRing R] (P : ℕ → Ideal R)
    (hp : ∀ k, (P k).IsPrime) (hlt : ∀ k, P (k + 1) < P k) :
    ringKrullDim R = ⊤ := by
  have hanti : StrictAnti P := strictAnti_nat_of_succ_lt hlt
  refine ENat.WithBot.eq_top_iff_forall_ge.mpr fun N => ?_
  refine Order.le_krullDim_iff.mpr ⟨LTSeries.mk N
    (fun i : Fin (N + 1) => (⟨P (N - (i : ℕ)), hp _⟩ : PrimeSpectrum R)) ?_, rfl⟩
  intro i j hij
  have hij' : (i : ℕ) < (j : ℕ) := hij
  have hjN : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
  have hsub : N - (j : ℕ) < N - (i : ℕ) :=
    Nat.sub_lt_sub_left (lt_of_lt_of_le hij' hjN) hij'
  exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (hanti hsub)

/-! ## The chain of ideals attached to an order function -/

variable {R : Type*} [CommRing R]

/-- The set of `x : R` whose order function `v x` dominates every constant multiple of
`n ↦ n ^ k`, on a set of indices belonging to the hyperfilter. -/
def orderDom (v : R → ℕ → ℕ∞) (k : ℕ) : Set R :=
  {x | ∀ m : ℕ, {n : ℕ | ((m * n ^ k : ℕ) : ℕ∞) ≤ v x n} ∈ hyperfilter ℕ}

/-- `{n | n ^ k = 0} ⊆ {0}`, the finiteness fact used throughout. -/
private theorem pow_eq_zero_subset (k : ℕ) : {n : ℕ | n ^ k = 0} ⊆ {0} := by
  intro n hn
  simpa using (Nat.pow_eq_zero.mp hn).1

section

variable (v : R → ℕ → ℕ∞) (hzero : ∀ n, v 0 n = ⊤)
  (hmul : ∀ x y n, v (x * y) n = v x n + v y n)
  (hadd : ∀ x y n, min (v x n) (v y n) ≤ v (x + y) n)

include hzero hmul hadd

/-- `orderDom v k` is an ideal of `R`. -/
def orderIdeal (k : ℕ) : Ideal R where
  carrier := orderDom v k
  zero_mem' := by
    intro m
    exact Filter.univ_mem' fun n => by simp [hzero n]
  add_mem' := by
    rintro a b ha hb m
    refine Filter.mem_of_superset (Filter.inter_mem (ha m) (hb m)) ?_
    rintro n ⟨hn1, hn2⟩
    simp only [Set.mem_ofPred_eq] at hn1 hn2 ⊢
    exact le_trans (le_min hn1 hn2) (hadd a b n)
  smul_mem' := by
    rintro c x hx m
    refine Filter.mem_of_superset (hx m) ?_
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    refine hn.trans ?_
    rw [smul_eq_mul, hmul c x n]
    exact le_add_self

@[simp] theorem mem_orderIdeal {k : ℕ} {x : R} :
    x ∈ orderIdeal v hzero hmul hadd k ↔
      ∀ m : ℕ, {n : ℕ | ((m * n ^ k : ℕ) : ℕ∞) ≤ v x n} ∈ hyperfilter ℕ :=
  Iff.rfl

/-- Each `orderIdeal v k` is prime. -/
theorem orderIdeal_isPrime (hone : ∀ n, v 1 n = 0) (k : ℕ) :
    (orderIdeal v hzero hmul hadd k).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one, mem_orderIdeal]
    intro h
    refine Filter.notMem_hyperfilter_of_finite
      (Set.Finite.subset (Set.finite_singleton 0) ?_) (h 1)
    refine fun n hn => pow_eq_zero_subset k ?_
    have hn' : ((1 * n ^ k : ℕ) : ℕ∞) ≤ 0 := by
      simpa only [Set.mem_ofPred_eq, hone n] using hn
    have : (1 * n ^ k : ℕ) = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hn'
    simpa using this
  · intro x y hxy
    by_contra hc
    push Not at hc
    obtain ⟨hx, hy⟩ := hc
    simp only [mem_orderIdeal, not_forall] at hx hy
    obtain ⟨m₁, hm₁⟩ := hx
    obtain ⟨m₂, hm₂⟩ := hy
    rw [mem_orderIdeal] at hxy
    have h1 : {n : ℕ | ((m₁ * n ^ k : ℕ) : ℕ∞) ≤ v x n}ᶜ ∈ hyperfilter ℕ :=
      Ultrafilter.compl_mem_iff_notMem.mpr hm₁
    have h2 : {n : ℕ | ((m₂ * n ^ k : ℕ) : ℕ∞) ≤ v y n}ᶜ ∈ hyperfilter ℕ :=
      Ultrafilter.compl_mem_iff_notMem.mpr hm₂
    have hbig := Filter.inter_mem (Filter.inter_mem (hxy (m₁ + m₂ + 1)) h1) h2
    refine Filter.notMem_hyperfilter_of_finite
      (Set.Finite.subset (Set.finite_singleton 0) ?_) hbig
    rintro n ⟨⟨hn0, hn1⟩, hn2⟩
    refine pow_eq_zero_subset k ?_
    have hx' : v x n ≤ ((m₁ * n ^ k : ℕ) : ℕ∞) := le_of_not_ge hn1
    have hy' : v y n ≤ ((m₂ * n ^ k : ℕ) : ℕ∞) := le_of_not_ge hn2
    have hle : v (x * y) n ≤ (((m₁ * n ^ k + m₂ * n ^ k : ℕ)) : ℕ∞) := by
      rw [hmul x y n]
      push_cast
      exact add_le_add hx' hy'
    have hnat : (m₁ + m₂ + 1) * n ^ k ≤ m₁ * n ^ k + m₂ * n ^ k := by
      exact_mod_cast le_trans hn0 hle
    have hstep : m₁ * n ^ k + m₂ * n ^ k + n ^ k ≤ m₁ * n ^ k + m₂ * n ^ k + 0 := by
      simpa [add_mul, add_comm, add_left_comm, add_assoc] using hnat
    exact Nat.le_zero.mp (Nat.le_of_add_le_add_left hstep)

/-- The chain is decreasing: `orderDom v (k+1) ⊆ orderDom v k`. -/
theorem orderIdeal_succ_le (k : ℕ) :
    orderIdeal v hzero hmul hadd (k + 1) ≤ orderIdeal v hzero hmul hadd k := by
  intro x hx m
  refine Filter.mem_of_superset
    (Filter.inter_mem (hx m) (Filter.mem_hyperfilter_of_finite_compl (s := Set.Ici 1)
      (by simp))) ?_
  rintro n ⟨hn, hn1⟩
  simp only [Set.mem_ofPred_eq] at hn ⊢
  have hn1' : 1 ≤ n := hn1
  refine le_trans ?_ hn
  exact_mod_cast Nat.mul_le_mul_left m (Nat.pow_le_pow_right hn1' (Nat.le_succ k))

/-- **Strictness**, given a witness with order profile exactly `n ↦ n ^ (k + 2)`. -/
theorem orderIdeal_succ_lt (hsurj : ∀ k : ℕ, ∃ x : R, ∀ n, v x n = ((n ^ k : ℕ) : ℕ∞)) (k : ℕ) :
    orderIdeal v hzero hmul hadd (k + 2) < orderIdeal v hzero hmul hadd (k + 1) := by
  refine lt_of_le_of_ne (orderIdeal_succ_le v hzero hmul hadd (k + 1)) ?_
  obtain ⟨x, hx⟩ := hsurj (k + 2)
  intro heq
  -- `x ∈ orderIdeal (k+1)`
  have hmem : x ∈ orderIdeal v hzero hmul hadd (k + 1) := by
    rw [mem_orderIdeal]
    intro m
    refine Filter.mem_of_superset (Filter.mem_hyperfilter_of_finite_compl (s := Set.Ici m)
      (by simp)) ?_
    intro n hn
    have hn' : m ≤ n := hn
    change ((m * n ^ (k + 1) : ℕ) : ℕ∞) ≤ v x n
    rw [hx n]
    have : m * n ^ (k + 1) ≤ n ^ (k + 2) := by
      calc m * n ^ (k + 1) ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ hn'
        _ = n ^ (k + 2) := by ring
    exact_mod_cast this
  -- but `x ∉ orderIdeal (k+2)`
  have hnot : x ∉ orderIdeal v hzero hmul hadd (k + 2) := by
    rw [mem_orderIdeal]
    intro h
    refine Filter.notMem_hyperfilter_of_finite
      (Set.Finite.subset (Set.finite_singleton 0) ?_) (h 2)
    intro n hn
    have hn' : ((2 * n ^ (k + 2) : ℕ) : ℕ∞) ≤ ((n ^ (k + 2) : ℕ) : ℕ∞) := by
      simpa only [Set.mem_ofPred_eq, hx n] using hn
    have hnat : 2 * n ^ (k + 2) ≤ n ^ (k + 2) := by exact_mod_cast hn'
    refine pow_eq_zero_subset (k + 2) ?_
    change n ^ (k + 2) = 0
    generalize n ^ (k + 2) = a at hnat ⊢
    omega
  exact hnot (heq ▸ hmem)

end

/-! ## The criterion -/

/-- **Infinite Krull dimension from an order function with unbounded polynomial profiles.**

If `v x : ℕ → ℕ∞` is a coordinatewise valuation-like order function on a commutative ring `R`
(`hv_zero`, `hv_one`, `hv_mul`, `hv_add`) and for every `k` some element of `R` has order profile
exactly `n ↦ n ^ k` (`hv_surj`), then `ringKrullDim R = ⊤`.

The primes are the "growth-rate" ideals `orderDom v k` cut out by a free ultrafilter on `ℕ`;
`orderDom v 1 ⊋ orderDom v 2 ⊋ ⋯` is an infinite strictly decreasing chain. -/
theorem ringKrullDim_eq_top_of_orderValuation {R : Type*} [CommRing R] (v : R → ℕ → ℕ∞)
    (hv_one : ∀ n, v 1 n = 0)
    (hv_zero : ∀ n, v 0 n = ⊤)
    (hv_mul : ∀ x y n, v (x * y) n = v x n + v y n)
    (hv_add : ∀ x y n, min (v x n) (v y n) ≤ v (x + y) n)
    (hv_surj : ∀ k : ℕ, ∃ x : R, ∀ n, v x n = ((n ^ k : ℕ) : ℕ∞)) :
    ringKrullDim R = ⊤ :=
  ringKrullDim_eq_top_of_strictAnti
    (fun k => orderIdeal v hv_zero hv_mul hv_add (k + 1))
    (fun k => orderIdeal_isPrime v hv_zero hv_mul hv_add hv_one (k + 1))
    (fun k => orderIdeal_succ_lt v hv_zero hv_mul hv_add hv_surj k)

end DartLean
