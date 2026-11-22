module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

namespace DartLean

/-!
# Infinite Krull dimension from an ultrafilter of valuations

A commutative ring `A` carrying infinitely many independent `ℕ`-valued "orders" (valuations)
indexed by a set `ι` has infinite Krull dimension as soon as the orders are *unbounded relative to
each other*: the nonstandard value group `∏_𝒰 ℕ` attached to a nonprincipal ultrafilter `𝒰` on `ι`
has an infinite chain of convex subgroups, and each of them pulls back to a prime ideal of `A`.

The data is packaged in `UOrd.Data A ι` as a family of *filtration sets* `S i N ⊆ A`
("`ord_i x ≥ N`") rather than as valuation functions, which keeps `ord_i 0 = ∞` from ever having to
be spelled out.  For a growth rate `g : ι → ℕ` the associated prime is

  `ordIdeal D g = {x : A | ∀ m : ℕ, {i | ord_i x ≥ m * g i} ∈ 𝒰}`,

i.e. "`ord_i x` is `𝒰`-infinitely larger than `g i`".  If `g ≪ g'` in the sense that the two
ideals differ, the ideals themselves are nested strictly the other way, and a chain
`g 0 ≤ g 1 ≤ ⋯` of growth rates that are pairwise separated in this way produces primes
`ordIdeal D (g 0) ⊋ ordIdeal D (g 1) ⊋ ⋯` of every finite length, whence
`ringKrullDim A = ⊤` (`UOrd.ringKrullDim_eq_top_of_ordChain`).

The motivating instances are infinite products (`∏_p ℤ_p`, `DartLean/Slop/Rings/R_105`) and
restricted products (the finite adeles, `DartLean/Slop/Rings/R_151`) of discrete valuation rings,
where `g k i = (p i) ^ k` works.  Note that the `bdd` field below only asks that each *fixed*
`r : A` be `𝒰`-almost-everywhere of order `≥ 0`; that is what makes the restricted-product case
(where a finite adele has negative order at finitely many places) work, given
`Filter.hyperfilter_le_cofinite`.
-/

namespace UOrd

open Filter

/-- A family of `ℕ`-indexed filtrations `S i N = {x | ord_i x ≥ N}` of a commutative ring `A`,
indexed by `i : ι`, together with an ultrafilter `𝒰` on `ι` for which every ring element is
almost-everywhere of nonnegative order.

The `cancel` field is the only substantive axiom: it says each `ord_i` is *additive* enough that
`ord_i (x * y) ≥ a + b` together with `ord_i x < b` forces `ord_i y ≥ a`.  It holds in any
valuation ring, in particular in a DVR with `S i N = 𝔪ᵢ^N`. -/
structure Data (A : Type*) [CommRing A] (ι : Type*) where
  /-- The ultrafilter on the index set. -/
  𝒰 : Ultrafilter ι
  /-- `S i N` is "`ord_i x ≥ N`". -/
  S : ι → ℕ → Set A
  zero_mem : ∀ i N, (0 : A) ∈ S i N
  add_mem : ∀ (i N) (x y : A), x ∈ S i N → y ∈ S i N → x + y ∈ S i N
  mul_mem : ∀ (i a b) (x y : A), x ∈ S i a → y ∈ S i b → x * y ∈ S i (a + b)
  antitone : ∀ (i) (a b : ℕ), a ≤ b → S i b ⊆ S i a
  cancel : ∀ (i a b) (x y : A), x * y ∈ S i (a + b) → x ∉ S i b → y ∈ S i a
  one_notMem : ∀ i, (1 : A) ∉ S i 1
  bdd : ∀ r : A, {i | r ∈ S i 0} ∈ 𝒰

variable {A : Type*} [CommRing A] {ι : Type*}

/-- The ideal of elements whose order is `𝒰`-infinitely larger than the growth rate `g`. -/
def ordIdeal (D : Data A ι) (g : ι → ℕ) : Ideal A where
  carrier := {x : A | ∀ m : ℕ, {i | x ∈ D.S i (m * g i)} ∈ D.𝒰}
  zero_mem' m := Filter.mem_of_superset Filter.univ_mem fun i _ => D.zero_mem i _
  add_mem' {x y} hx hy m :=
    Filter.mem_of_superset (Filter.inter_mem (hx m) (hy m)) fun _ hi => D.add_mem _ _ _ _ hi.1 hi.2
  smul_mem' c x hx m := by
    refine Filter.mem_of_superset (Filter.inter_mem (D.bdd c) (hx m)) ?_
    rintro i ⟨h1, h2⟩
    have := D.mul_mem i 0 (m * g i) _ _ h1 h2
    rwa [zero_add] at this

@[simp]
theorem mem_ordIdeal {D : Data A ι} {g : ι → ℕ} {x : A} :
    x ∈ ordIdeal D g ↔ ∀ m : ℕ, {i | x ∈ D.S i (m * g i)} ∈ D.𝒰 := Iff.rfl

/-- **The order ideal is prime.**  Properness is `one_notMem`; primality is `Data.cancel` fed
through the ultrafilter: if `ord x` fails to dominate `m₀ * g` on a `𝒰`-large set, the excess order
of `x * y` over `(m + m₀) * g` must be carried by `y`. -/
theorem ordIdeal_isPrime (D : Data A ι) {g : ι → ℕ} (hg : ∀ i, 1 ≤ g i) :
    (ordIdeal D g).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    intro hone
    have h1 := hone 1
    have hempty : {i | (1 : A) ∈ D.S i (1 * g i)} = (∅ : Set ι) := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
      intro hi
      exact D.one_notMem i (D.antitone i 1 (1 * g i) (by simpa using hg i) hi)
    exact Filter.empty_notMem (D.𝒰 : Filter ι) (hempty ▸ h1)
  · intro x y hxy
    by_cases hx : x ∈ ordIdeal D g
    · exact Or.inl hx
    · refine Or.inr fun m => ?_
      simp only [mem_ordIdeal, not_forall] at hx
      obtain ⟨m₀, hm₀⟩ := hx
      have hcompl : {i | x ∈ D.S i (m₀ * g i)}ᶜ ∈ D.𝒰 :=
        Ultrafilter.compl_mem_iff_notMem.mpr hm₀
      refine Filter.mem_of_superset (Filter.inter_mem hcompl (hxy (m + m₀))) ?_
      rintro i ⟨h1, h2⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at h1 h2
      refine D.cancel i (m * g i) (m₀ * g i) x y ?_ h1
      rwa [show (m + m₀) * g i = m * g i + m₀ * g i from by ring] at h2

/-- Faster-growing rates give smaller ideals. -/
theorem ordIdeal_mono (D : Data A ι) {g g' : ι → ℕ} (h : ∀ i, g i ≤ g' i) :
    ordIdeal D g' ≤ ordIdeal D g := fun _ hx m =>
  Filter.mem_of_superset (hx m) fun i hi =>
    D.antitone i _ _ (Nat.mul_le_mul_left m (h i)) hi

/-- **Infinite Krull dimension from an infinite chain of growth rates.**  Given growth rates
`g 0 ≤ g 1 ≤ ⋯` (pointwise) that are pairwise separated — for each `k` some element of `A` has
order dominating every multiple of `g k` but not of `g (k+1)` — the primes `ordIdeal D (g k)` form
a strictly decreasing chain of every finite length, so `ringKrullDim A = ⊤`. -/
theorem ringKrullDim_eq_top_of_ordChain (D : Data A ι) (g : ℕ → ι → ℕ)
    (hg : ∀ k i, 1 ≤ g k i) (hmono : ∀ k i, g k i ≤ g (k + 1) i)
    (hsep : ∀ k, ∃ x : A, x ∈ ordIdeal D (g k) ∧ x ∉ ordIdeal D (g (k + 1))) :
    ringKrullDim A = ⊤ := by
  set P : ℕ → PrimeSpectrum A := fun k => ⟨ordIdeal D (g k), ordIdeal_isPrime D (hg k)⟩ with hP
  have hstep : ∀ k, P (k + 1) < P k := by
    intro k
    obtain ⟨x, hx, hx'⟩ := hsep k
    refine lt_of_le_of_ne (ordIdeal_mono D (hmono k)) ?_
    intro hEq
    have hIdeal : ordIdeal D (g (k + 1)) = ordIdeal D (g k) :=
      congrArg PrimeSpectrum.asIdeal hEq
    exact hx' (by rw [hIdeal]; exact hx)
  have hanti : StrictAnti P := strictAnti_nat_of_succ_lt hstep
  rw [show ringKrullDim A = Order.krullDim (PrimeSpectrum A) from rfl,
    Order.krullDim_eq_top_iff]
  refine ⟨fun n => ⟨LTSeries.mk n (fun j => P (n - (j : ℕ))) ?_, rfl⟩⟩
  intro j j' hjj'
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hj' : (j' : ℕ) ≤ n := Nat.lt_succ_iff.mp j'.isLt
  exact hanti (by omega : n - (j' : ℕ) < n - (j : ℕ))

end UOrd

end DartLean
