module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Radicals.MSystem
public import DartLean.Slop.RingProperties.P_46.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100452` — a 2-primal π-regular ring has classical Krull dimension `0`

**Citation** (`T_100452/CITE.yaml`): Y. Hirano, *Some studies on strongly π-regular rings*,
Math. J. Okayama Univ. **20** (1978) 141–149, **Theorem 1, (2) ⟹ (7), p. 143**: if `R` is an
*N-ring* (prime radical = set of nilpotents) and π-regular, then every proper prime ideal of `R` is
a maximal one-sided ideal.  An N-ring is exactly a 2-primal ring in DaRT's minimal-primes sense by
G. Shin, Trans. Amer. Math. Soc. **184** (1973), Proposition 1.11 (see `P_34`).  We
formalize a consequence of the forward direction (a prime that is a maximal one-sided ideal is
in particular maximal among primes): every prime two-sided ideal is maximal among primes, which is
"classical Krull dimension `0`" (`DIM_000001`, `ringClassicalKrullDim`).

**Proof** (`le_of_isPrime_le_of_isPrimeIdeal`).  Let `P` be prime and `Q ≤ P` a minimal prime
(`exists_isMinimalPrimeIdeal_le`); 2-primal says `Q` is completely prime.  For `x ∈ P` pick
`x ^ n * y * x ^ n = x ^ n`.  If `x ∉ Q` then `x ^ n ∉ Q`, and `x ^ n * (y * x ^ n - 1) = 0 ∈ Q`
gives `y * x ^ n - 1 ∈ Q ≤ P`; with `y * x ^ n ∈ P` this puts `1 ∈ P`.  Hence `P ≤ Q`, and the
same argument applied to any prime `P' ≥ P` gives `P' ≤ Q ≤ P`: every prime is maximal among
primes.  (So in fact only "every prime contains a completely prime ideal" is used.)

**The 2-primal hypothesis is necessary**: `k · 1 + M_∞^fin(k)` (scalars plus finitary
matrices over a field `k`) is algebraic over `k`, hence strongly π-regular, but has the chain of
primes `0 ⊊ M_∞^fin(k)`.  The converse fails too (the first Weyl algebra over `ℚ` is a simple
domain — 2-primal, dimension `0` — but not π-regular), so the rule is `variety: 0`.

**Statement vs entry:** exactly the entry (which already generalized the originally proposed
"strongly π-regular" to "π-regular"); `Nontrivial R` is added (DaRT's standing assumption; the
zero ring has dimension `⊥`). -/

variable {R : Type u} [Ring R]

/-- In a π-regular ring, a prime (indeed any proper two-sided) ideal `P` containing a
completely prime ideal `Q` is contained in `Q`. -/
theorem le_of_isPrime_le_of_isPrimeIdeal (hπ : P_46 R) {P Q : TwoSidedIdeal R} (hP : P ≠ ⊤)
    (hQ : Q.asIdeal.IsPrime) (hQP : Q ≤ P) : P ≤ Q := by
  have hπ : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n := hπ
  intro x hxP
  obtain ⟨y, n, hn, hxy⟩ := hπ x
  by_contra hxQ
  have hxnQ : x ^ n ∉ Q.asIdeal := fun h =>
    hxQ (by simpa [TwoSidedIdeal.mem_asIdeal] using hQ.mem_of_pow_mem n h)
  have hzero : x ^ n * (y * x ^ n - 1) ∈ Q.asIdeal := by
    have : x ^ n * (y * x ^ n - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hxy, sub_self]
    rw [this]; exact Q.asIdeal.zero_mem
  have h1 : y * x ^ n - 1 ∈ Q := by
    simpa [TwoSidedIdeal.mem_asIdeal] using (hQ.mem_or_mem hzero).resolve_left hxnQ
  have hxnP : x ^ n ∈ P := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [pow_succ]
    exact P.mul_mem_left _ _ hxP
  refine hP ((TwoSidedIdeal.one_mem_iff P).mp ?_)
  have : (1 : R) = y * x ^ n - (y * x ^ n - 1) := by abel
  rw [this]
  exact P.sub_mem (P.mul_mem_left _ _ hxnP) (hQP h1)

/-- **T_100452**: a nontrivial 2-primal π-regular ring has classical Krull dimension `0`. -/
@[dart_ring_theorem]
theorem T_100452 [Nontrivial R] : P_34 R ∧ P_46 R → ringClassicalKrullDim R = 0 := by
  rintro ⟨h2, hπ⟩
  have h2 : ∀ P : TwoSidedIdeal R, Minimal IsPrimeIdeal P → P.asIdeal.IsPrime := h2
  have hmax : ∀ P : {P : TwoSidedIdeal R // IsPrimeIdeal P}, IsMax P := by
    rintro ⟨P, hP⟩ ⟨P', hP'⟩ hPP'
    obtain ⟨Q, hQmin, hQP⟩ := exists_isMinimalPrimeIdeal_le hP
    exact (le_of_isPrime_le_of_isPrimeIdeal hπ hP'.1 (h2 Q hQmin)
      (hQP.trans hPP')).trans hQP
  exact le_antisymm (Order.krullDim_nonpos_iff_forall_isMax.mpr hmax) Order.krullDim_nonneg

end DartLean
