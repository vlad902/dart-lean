module

public import Mathlib.RingTheory.AdicCompletion.Algebra

@[expose] public section

/-!
# `I`-adic completions are domains when the associated graded ring is

The classical statement (Atiyah–Macdonald Ch. 10, Ex. 10.6; Bourbaki *CA* III §2 no. 8) is
"a separated filtered ring whose associated graded ring is a domain is a domain".  Mathlib has
no associated graded ring of a filtration, but the *only* consequence of "`gr_I A` is a domain"
that the argument uses is the elementary statement

`u ∈ Iᵃ \ Iᵃ⁺¹`, `v ∈ I^b \ I^{b+1}` ⟹ `u v ∉ I^{a+b+1}`,

which is `AdicTower.StrictPow` below and can usually be checked by hand for a concrete `I`.
Given that, `AdicTower.noZeroDivisors_of_tower` shows *any* ring `S` mapping compatibly and
separatedly onto the tower `A ⧸ Iⁿ` has no zero divisors.  This covers both Mathlib's
`AdicCompletion` (commutative — `AdicTower.isDomain_adicCompletion`) and hand-built
noncommutative completions such as the Magnus algebra `ℚ⟪X, Y⟫` (`RING_000192`), which is why
the statement is phrased for an arbitrary tower rather than for `AdicCompletion` only.

The two ready-made sources of `StrictPow` here are
`AdicTower.strictPow_span_singleton` (`I = (p)` with `p` prime in a domain — this is
`RING_000092`, `I = (x² + y² − 1) ⊆ ℝ[x, y]`) and, in
`DartLean/Slop/FreeAlgebra/FreeAlgebraOrder.lean`, the augmentation ideal of a free algebra.
-/

namespace DartLean

namespace AdicTower

variable {A : Type*} [Ring A]

/-- `I` is **strictly multiplicative**: the multiplication
`Iᵃ/Iᵃ⁺¹ × I^b/I^{b+1} → I^{a+b}/I^{a+b+1}` on the associated graded ring kills no pair of
nonzero classes.  This is the only consequence of "`gr_I A` is a domain" used below. -/
def StrictPow (I : Ideal A) : Prop :=
  ∀ (a b : ℕ) (u v : A), u ∈ I ^ a → u ∉ I ^ (a + 1) → v ∈ I ^ b → v ∉ I ^ (b + 1) →
    u * v ∉ I ^ (a + b + 1)

section Tower

variable {S : Type*} [Ring S] (I : Ideal A) [I.IsTwoSided]

/-- The tower `A ⧸ Iⁿ` starts at the zero ring, so every projection kills everything at
level `0`. -/
theorem eval_zero_eq_zero (π : ∀ n : ℕ, S →+* A ⧸ I ^ n) (s : S) : π 0 s = 0 := by
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (I := I ^ 0) (π 0 s)
  rw [← hu, Ideal.Quotient.eq_zero_iff_mem]
  have htop : (I ^ 0 : Ideal A) = ⊤ := by simp
  rw [htop]
  trivial

/-- Compatibility of the tower, iterated: a representative that works at level `n` works at
every lower level. -/
theorem compat_le {π : ∀ n : ℕ, S →+* A ⧸ I ^ n}
    (hcomp : ∀ (n : ℕ) (s : S) (u : A),
      π (n + 1) s = Ideal.Quotient.mk (I ^ (n + 1)) u → π n s = Ideal.Quotient.mk (I ^ n) u)
    {m n : ℕ} (hmn : m ≤ n) (s : S) (u : A)
    (h : π n s = Ideal.Quotient.mk (I ^ n) u) : π m s = Ideal.Quotient.mk (I ^ m) u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simpa using h
  | succ k ih =>
      refine ih ?_
      exact hcomp (m + k) s u (by rw [← Nat.add_assoc] at h; exact h)

/-- **Main lemma.**  A ring `S` that maps compatibly and separatedly onto the `I`-adic tower of
`A` has no zero divisors, as soon as `I` is strictly multiplicative. -/
theorem noZeroDivisors_of_tower (π : ∀ n : ℕ, S →+* A ⧸ I ^ n)
    (hsep : ∀ s : S, (∀ n, π n s = 0) → s = 0)
    (hcomp : ∀ (n : ℕ) (s : S) (u : A),
      π (n + 1) s = Ideal.Quotient.mk (I ^ (n + 1)) u → π n s = Ideal.Quotient.mk (I ^ n) u)
    (hstrict : StrictPow I) (f g : S) (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hf, hg⟩ := hc
  -- the least level at which `f` (resp. `g`) is visible
  have hexf : ∃ n, π n f ≠ 0 := by
    by_contra h; push Not at h; exact hf (hsep f h)
  have hexg : ∃ n, π n g ≠ 0 := by
    by_contra h; push Not at h; exact hg (hsep g h)
  classical
  set nf := Nat.find hexf with hnf
  set ng := Nat.find hexg with hng
  have hnf0 : nf ≠ 0 := by
    intro h
    exact (Nat.find_spec hexf) (by rw [← hnf, h]; exact eval_zero_eq_zero I π f)
  have hng0 : ng ≠ 0 := by
    intro h
    exact (Nat.find_spec hexg) (by rw [← hng, h]; exact eval_zero_eq_zero I π g)
  obtain ⟨a, ha⟩ : ∃ a, nf = a + 1 := ⟨nf - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ng = b + 1 := ⟨ng - 1, by omega⟩
  have hfa1 : π (a + 1) f ≠ 0 := by rw [← ha, hnf]; exact Nat.find_spec hexf
  have hga1 : π (b + 1) g ≠ 0 := by rw [← hb, hng]; exact Nat.find_spec hexg
  have hfa : π a f = 0 := by
    by_contra h
    have : nf ≤ a := Nat.find_le h
    omega
  have hgb : π b g = 0 := by
    by_contra h
    have : ng ≤ b := Nat.find_le h
    omega
  -- representatives at the top level `a + b + 1`
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (I := I ^ (a + b + 1)) (π (a + b + 1) f)
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (I := I ^ (a + b + 1)) (π (a + b + 1) g)
  have hu' : π (a + b + 1) f = Ideal.Quotient.mk (I ^ (a + b + 1)) u := hu.symm
  have hv' : π (a + b + 1) g = Ideal.Quotient.mk (I ^ (a + b + 1)) v := hv.symm
  have hua : π a f = Ideal.Quotient.mk (I ^ a) u :=
    compat_le I hcomp (by omega) f u hu'
  have hua1 : π (a + 1) f = Ideal.Quotient.mk (I ^ (a + 1)) u :=
    compat_le I hcomp (by omega) f u hu'
  have hvb : π b g = Ideal.Quotient.mk (I ^ b) v :=
    compat_le I hcomp (by omega) g v hv'
  have hvb1 : π (b + 1) g = Ideal.Quotient.mk (I ^ (b + 1)) v :=
    compat_le I hcomp (by omega) g v hv'
  have humem : u ∈ I ^ a := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hua]; exact hfa
  have hunot : u ∉ I ^ (a + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hua1]; exact hfa1
  have hvmem : v ∈ I ^ b := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hvb]; exact hgb
  have hvnot : v ∉ I ^ (b + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hvb1]; exact hga1
  refine hstrict a b u v humem hunot hvmem hvnot ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← hu', ← hv', ← map_mul, hfg, map_zero]

end Tower

/-! ### The principal-prime case -/

/-- If `p` is prime in a domain `A` then `I = (p)` is strictly multiplicative: this is just
"`p^{a+b}·u'v' ∈ (p^{a+b+1})` forces `p ∣ u'` or `p ∣ v'`".  The associated graded ring is
`(A/p)[T]`. -/
theorem strictPow_span_singleton {A : Type*} [CommRing A] [IsDomain A] {p : A} (hp : Prime p) :
    StrictPow (Ideal.span {p}) := by
  intro a b u v hu hu' hv hv' huv
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu hv huv
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu' hv'
  obtain ⟨u₁, rfl⟩ := hu
  obtain ⟨v₁, rfl⟩ := hv
  have hpu : ¬ p ∣ u₁ := fun ⟨c, hc⟩ => hu' ⟨c, by rw [hc, pow_succ]; ring⟩
  have hpv : ¬ p ∣ v₁ := fun ⟨c, hc⟩ => hv' ⟨c, by rw [hc, pow_succ]; ring⟩
  obtain ⟨w, hw⟩ := huv
  have hpow : p ^ (a + b) * (u₁ * v₁) = p ^ (a + b) * (p * w) := by
    have : p ^ (a + b) * (p * w) = p ^ (a + b + 1) * w := by ring
    rw [this, ← hw]; ring
  have hpne : (p : A) ^ (a + b) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : u₁ * v₁ = p * w := mul_left_cancel₀ hpne hpow
  rcases hp.2.2 u₁ v₁ ⟨w, this⟩ with h | h
  · exact hpu h
  · exact hpv h

/-! ### Mathlib's `AdicCompletion` -/

section AdicCompletion

variable {A : Type*} [CommRing A] (I : Ideal A)

open AdicCompletion in
/-- Compatibility of the projections `AdicCompletion.evalₐ` with the tower. -/
theorem evalₐ_compat (n : ℕ) (x : AdicCompletion I A) (u : A)
    (h : evalₐ I (n + 1) x = Ideal.Quotient.mk (I ^ (n + 1)) u) :
    evalₐ I n x = Ideal.Quotient.mk (I ^ n) u := by
  set y : AdicCompletion I A := x - of I A u with hy
  have hy1 : evalₐ I (n + 1) y = 0 := by
    rw [hy, map_sub, h, evalₐ_of]; ring
  have hval1 : y.val (n + 1) = 0 := by
    have h1 : (I : Ideal A) ^ (n + 1) ≤ I ^ (n + 1) • ⊤ := by simp
    have := factor_evalₐ_eq_eval (I := I) y h1
    rw [hy1, map_zero] at this
    exact this.symm
  have hval0 : y.val n = 0 := by
    have := transitionMap_comp_eval_apply I A (Nat.le_succ n) y
    rw [hval1, map_zero] at this
    exact this.symm
  have hy0 : evalₐ I n y = 0 := by
    have h2 : ((I : Ideal A) ^ n • ⊤ : Ideal A) ≤ I ^ n := by simp
    have := factor_eval_eq_evalₐ (I := I) y h2
    rw [show eval I A n y = y.val n from rfl, hval0, map_zero] at this
    exact this.symm
  rw [hy, map_sub, evalₐ_of, sub_eq_zero] at hy0
  exact hy0

/-- **The `I`-adic completion of a commutative ring is a domain** as soon as `I` is strictly
multiplicative (i.e. `gr_I A` is a domain) and the completion is nontrivial. -/
theorem isDomain_adicCompletion [Nontrivial (AdicCompletion I A)] (h : StrictPow I) :
    IsDomain (AdicCompletion I A) := by
  have hnzd : NoZeroDivisors (AdicCompletion I A) := by
    refine ⟨fun {f g} hfg => ?_⟩
    refine noZeroDivisors_of_tower I (fun n => (AdicCompletion.evalₐ I n).toRingHom)
      (fun s hs => ?_) (fun n s u hu => evalₐ_compat I n s u hu) h f g hfg
    refine AdicCompletion.ext_evalₐ fun n => ?_
    simpa using hs n
  exact IsDomain.mk

end AdicCompletion

end AdicTower

end DartLean
