module

public import DartLean.Slop.CommutativeAlgebra.ContinuousMapPrimeChain
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

/-! # Infinite Krull dimension from "flat roots" above a minimal prime

`CXPrime.exists_isPrime_between` shows that in `C(X, ℝ)` nothing covers a minimal prime.  The
argument only uses one property of the ring: every `f` has a "flat root" `g` with

* `ann f ⊇ ann g` (for `C(X, ℝ)`, `g` vanishes exactly where `f` does), and
* `f ^ (n + 1) ∣ g` for every `n` (for `C(X, ℝ)`, `g = e(f²)` with `e t = exp (-1/t)`).

Here this is abstracted (`HasFlatRoots`), and iterated: if a minimal prime `P` lies strictly
below a prime `Q`, then `Q > Q₁ > Q₂ > ⋯ > P` is an infinite descending chain of primes, so
`ringKrullDim R = ⊤` (`ringKrullDim_eq_top_of_minimalPrimes_lt`).  This applies to `C(X, ℝ)` for
every `X` (`CXPrime.hasFlatRoots`) and to rings of smooth germs (`R_155`).  Compare
Gillman–Jerison, *Rings of Continuous Functions*, 14.8–14.9 (no prime of `C(X)` is an immediate
successor of a minimal prime).
-/

namespace DartLean

namespace MinPrimeChain

variable {R : Type*} [CommRing R]

/-- Every element `f` has a "flat root" `g`: `g` is divisible by every power of `f`, and
anything killing `g` kills `f`. -/
def HasFlatRoots (R : Type*) [CommRing R] : Prop :=
  ∀ f : R, ∃ g : R, (∀ y, g * y = 0 → f * y = 0) ∧ ∀ n : ℕ, f ^ (n + 1) ∣ g

/-- **Nothing covers a minimal prime** in a reduced ring with flat roots: if `P` is minimal,
`Q ⊇ P` is prime and `f ∈ Q \ P`, there is a prime `Q'` with `P < Q' ≤ Q` and `f ∉ Q'`. -/
theorem exists_isPrime_between [IsReduced R] (hR : HasFlatRoots R) {P Q : Ideal R}
    (hP : P ∈ minimalPrimes R) [hQ : Q.IsPrime] (hPQ : P ≤ Q) {f : R} (hfQ : f ∈ Q)
    (hfP : f ∉ P) : ∃ Q' : Ideal R, Q'.IsPrime ∧ P < Q' ∧ Q' ≤ Q ∧ f ∉ Q' := by
  have hPp : P.IsPrime := hP.1.1
  obtain ⟨g, hann, hdiv⟩ := hR f
  have hgP : g ∉ P := by
    intro hg
    obtain ⟨y, hyP, hgy⟩ := CXPrime.exists_mul_eq_zero_of_mem_minimalPrimes hP hg
    have hfy : f * y ∈ P := (hann y hgy).symm ▸ P.zero_mem
    exact hfP ((hPp.mem_or_mem hfy).resolve_right hyP)
  set S : Submonoid R := Q.primeCompl ⊔ Submonoid.powers f
  set I : Ideal R := P ⊔ Ideal.span {g}
  have hdisj : Disjoint (I : Set R) S := by
    rw [Set.disjoint_left]
    intro z hzI hzS
    obtain ⟨s, hs, t, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hzS
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hzI
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    obtain ⟨w, hw⟩ := hdiv n
    have hkey : f ^ n * (s - r * f * w) ∈ P := by
      have : f ^ n * (s - r * f * w) = p := by
        rw [hw] at hpq
        linear_combination (-1 : R) * hpq
      exact this ▸ hp
    have hfn : f ^ n ∉ P := fun h => hfP (hPp.mem_of_pow_mem n h)
    have h1 : s - r * f * w ∈ Q := hPQ ((hPp.mem_or_mem hkey).resolve_left hfn)
    have h2 : r * f * w ∈ Q := Q.mul_mem_right _ (Q.mul_mem_left _ hfQ)
    exact hs (by simpa using Q.add_mem h1 h2)
  obtain ⟨Q', hQ', hIQ', hQ'S⟩ := Ideal.exists_le_prime_disjoint I S hdisj
  refine ⟨Q', hQ', lt_of_le_not_ge (le_trans le_sup_left hIQ') fun h => hgP (h ?_), ?_, ?_⟩
  · exact hIQ' (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))
  · intro z hz
    by_contra hzQ
    exact Set.disjoint_left.mp hQ'S hz (Submonoid.mem_sup_left (show z ∈ Q.primeCompl from hzQ))
  · intro h
    exact Set.disjoint_left.mp hQ'S h (Submonoid.mem_sup_right (Submonoid.mem_powers f))

/-- **Infinite Krull dimension.**  In a reduced ring with flat roots, a minimal prime strictly
below another prime starts an infinite descending chain of primes, so `ringKrullDim R = ⊤`. -/
theorem ringKrullDim_eq_top_of_minimalPrimes_lt [IsReduced R] (hR : HasFlatRoots R)
    {P Q : Ideal R} (hP : P ∈ minimalPrimes R) (hQ : Q.IsPrime) (hPQ : P < Q) :
    ringKrullDim R = ⊤ := by
  have hPp : P.IsPrime := hP.1.1
  let p : PrimeSpectrum R := ⟨P, hPp⟩
  let T := {q : PrimeSpectrum R // p < q}
  have hstep : ∀ q : T, ∃ q' : T, q'.val < q.val := by
    rintro ⟨q, hpq⟩
    have hlt : P < q.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hpq
    obtain ⟨f, hfq, hfP⟩ := Set.exists_of_ssubset hlt
    obtain ⟨Q', hQ', hPQ', hQ'q, hfQ'⟩ := exists_isPrime_between hR hP hlt.le hfq hfP
    exact ⟨⟨⟨Q', hQ'⟩, (PrimeSpectrum.asIdeal_lt_asIdeal p _).mp hPQ'⟩,
      (PrimeSpectrum.asIdeal_lt_asIdeal _ q).mp
        (show Q' < q.asIdeal from lt_of_le_of_ne hQ'q fun h => hfQ' (h ▸ hfq))⟩
  choose step hstep using hstep
  let q₀ : T := ⟨⟨Q, hQ⟩, (PrimeSpectrum.asIdeal_lt_asIdeal p _).mp hPQ⟩
  let s : ℕ → PrimeSpectrum R := fun k => (step^[k] q₀).val
  have hs : StrictAnti s := strictAnti_nat_of_succ_lt fun k => by
    change (step^[k + 1] q₀).val < (step^[k] q₀).val
    rw [Function.iterate_succ_apply']
    exact hstep _
  rw [ringKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨⟨n, fun i => s (n - i), fun i => hs (by
    have := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩, rfl⟩⟩

end MinPrimeChain

namespace CXPrime

variable {X : Type*} [TopologicalSpace X]

/-- `C(X, ℝ)` has flat roots: `g = e(f²)` with `e = expNegInvGlue` vanishes exactly where `f`
does and is divisible by every power of `f`. -/
theorem hasFlatRoots : MinPrimeChain.HasFlatRoots C(X, ℝ) := by
  intro f
  set e : C(ℝ, ℝ) := ⟨expNegInvGlue, expNegInvGlue.contDiff (n := 0).continuous⟩
  refine ⟨e.comp (f * f), fun y hy => ?_, fun n => ?_⟩
  · ext x
    have hx := congrArg (fun h : C(X, ℝ) => h x) hy
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, ContinuousMap.comp_apply,
      mul_eq_zero] at hx ⊢
    refine hx.imp (fun h => ?_) id
    change expNegInvGlue (f x * f x) = 0 at h
    rw [expNegInvGlue.zero_iff_nonpos] at h
    nlinarith [mul_self_nonneg (f x)]
  · obtain ⟨u, hu⟩ := exists_expNegInvGlue_eq_pow_mul (n + 1)
    refine ⟨f ^ (n + 1) * u.comp (f * f), ?_⟩
    ext x
    change expNegInvGlue (f x * f x) = _
    simp only [hu, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply]
    ring

/-- **`C(X, ℝ)` has infinite Krull dimension** as soon as some minimal prime lies strictly below
another prime. -/
theorem ringKrullDim_eq_top_of_lt {P Q : Ideal C(X, ℝ)} (hP : P ∈ minimalPrimes C(X, ℝ))
    (hQ : Q.IsPrime) (hPQ : P < Q) : ringKrullDim C(X, ℝ) = ⊤ :=
  MinPrimeChain.ringKrullDim_eq_top_of_minimalPrimes_lt hasFlatRoots hP hQ hPQ

end CXPrime

end DartLean
