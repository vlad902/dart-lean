module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Bezout
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Bézout by root extraction

The classical proof that the ring of **all** algebraic integers is a Bézout domain, factored into
ring-theoretic pieces that are independent of `ℂ` and of number fields:

* `Ideal.eq_span_singleton_of_pow_eq` — in a domain, if `I ≤ (d)` and `Iⁿ = (d)ⁿ` for some
  `n > 0`, then `I = (d)`.  (Colon-ideal cancellation: `I = (d)·(I : d)`, so
  `(d)ⁿ = (d)ⁿ·(I : d)ⁿ`, hence `(I : d)ⁿ = ⊤`.)
* `mem_of_pow_mem_integralClosure` / `dvd_of_pow_dvd_pow_integralClosure` — an integral closure
  inside a field is **root closed**, so `dⁿ ∣ xⁿ ⟹ d ∣ x` there.
* `exists_pow_eq_of_isAlgClosed_integralClosure` — an integral closure inside an algebraically
  closed field is closed under taking `n`-th roots (it is *absolutely* integrally closed).
* `Ideal.exists_pow_isPrincipal_of_finite_classGroup` — in a Dedekind domain with finite class
  group, every ideal has `I^{#Cl}` principal.
* `isBezout_of_rootClosed_of_exists_pow_span_pair` — the packaging: a root-closed domain in which
  every ideal `(a,b)` has some positive power equal to `(d)ⁿ` is Bézout.
-/

open scoped nonZeroDivisors

namespace DartLean

section Cancellation

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Root-extraction cancellation.**  In a commutative domain, if `I ≤ (d)` and `Iⁿ = (d)ⁿ`
for some `n > 0`, then `I = (d)`.

Proof: writing `C := (I : d)` for the colon ideal, `I ≤ (d)` gives `I = (d)·C`, so
`(d)ⁿ = Iⁿ = (d)ⁿ·Cⁿ`; comparing the generator `dⁿ` and cancelling it (a domain) gives
`1 ∈ Cⁿ ≤ C`, i.e. `d ∈ I`. -/
theorem Ideal.eq_span_singleton_of_pow_eq {I : Ideal R} {d : R} {n : ℕ} (hn : 0 < n)
    (hle : I ≤ Ideal.span {d}) (hpow : I ^ n = Ideal.span {d} ^ n) :
    I = Ideal.span {d} := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hI : I = ⊥ := le_bot_iff.mp (by simpa using hle)
    simp [hI]
  refine le_antisymm hle ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  set C : Ideal R := I.colon {d} with hCdef
  have hmulle : Ideal.span {d} * C ≤ I := by
    rw [Ideal.mul_le]
    rintro r hr s hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
    have hsd : s * d ∈ I := by simpa using (Submodule.mem_colon_singleton.mp hs)
    have hrw : d * t * s = t * (s * d) := by ring
    rw [hrw]
    exact I.mul_mem_left t hsd
  have hIC : I = Ideal.span {d} * C := by
    refine le_antisymm ?_ hmulle
    intro x hx
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hle hx)
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨z, Submodule.mem_colon_singleton.mpr (by simpa [mul_comm] using hx), rfl⟩
  have key : d ^ n ∈ Ideal.span {d} ^ n * C ^ n := by
    rw [← mul_pow, ← hIC, hpow, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul] at key
  obtain ⟨z, hzC, hz⟩ := key
  have hz1 : z = 1 := mul_left_cancel₀ (pow_ne_zero n hd) (by rw [hz, mul_one])
  subst hz1
  have h1C : (1 : R) ∈ C := Ideal.pow_le_self hn.ne' hzC
  simpa using Submodule.mem_colon_singleton.mp h1C

end Cancellation

section RootClosed

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- An integral closure inside a field is **root closed**: if `zⁿ` is integral (`n > 0`) then so
is `z`.  This is just `IsIntegral.of_pow`, packaged for `integralClosure`. -/
theorem mem_of_pow_mem_integralClosure {z : K} {n : ℕ} (hn : 0 < n)
    (h : z ^ n ∈ integralClosure A K) : z ∈ integralClosure A K :=
  IsIntegral.of_pow hn h

/-- In `integralClosure A K` (`K` a field), `dⁿ ∣ xⁿ` implies `d ∣ x`: the quotient `x/d`,
formed in `K`, has an integral `n`-th power, hence is itself integral. -/
theorem dvd_of_pow_dvd_pow_integralClosure {x d : integralClosure A K} {n : ℕ} (hn : 0 < n)
    (h : d ^ n ∣ x ^ n) : d ∣ x := by
  obtain ⟨y, hy⟩ := h
  have hyK : (x : K) ^ n = (d : K) ^ n * (y : K) := by exact_mod_cast congrArg Subtype.val hy
  rcases eq_or_ne d 0 with rfl | hd
  · have hxK : (x : K) ^ n = 0 := by simpa [zero_pow hn.ne'] using hyK
    have hx : x = 0 := by
      have : (x : K) = 0 := pow_eq_zero_iff hn.ne' |>.mp hxK
      exact Subtype.ext this
    simp [hx]
  · have hdK : (d : K) ≠ 0 := fun hc => hd (Subtype.ext (by simpa using hc))
    have hzn : ((x : K) / (d : K)) ^ n = (y : K) := by
      rw [div_pow, hyK, mul_comm, mul_div_assoc, div_self (pow_ne_zero n hdK), mul_one]
    have hzint : (x : K) / (d : K) ∈ integralClosure A K :=
      mem_of_pow_mem_integralClosure hn (by rw [hzn]; exact y.property)
    refine ⟨⟨_, hzint⟩, Subtype.ext ?_⟩
    change (x : K) = (d : K) * ((x : K) / (d : K))
    rw [mul_comm, div_mul_cancel₀ _ hdK]

/-- An integral closure inside an **algebraically closed** field is closed under extracting
`n`-th roots: `integralClosure A K` is absolutely integrally closed. -/
theorem exists_pow_eq_of_isAlgClosed_integralClosure [IsAlgClosed K]
    (c : integralClosure A K) {n : ℕ} (hn : 0 < n) : ∃ d : integralClosure A K, d ^ n = c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) hn
  refine ⟨⟨z, mem_of_pow_mem_integralClosure hn (by rw [hz]; exact c.property)⟩, Subtype.ext ?_⟩
  simpa using hz

end RootClosed

section ClassGroup

/-- In a Dedekind domain with **finite class group**, every ideal has a positive power that is
principal — namely the `#Cl(R)`-th power, since the class of `I` has order dividing `#Cl(R)`. -/
theorem Ideal.exists_pow_isPrincipal_of_finite_classGroup {S : Type*} [CommRing S]
    [IsDedekindDomain S] [Finite (ClassGroup S)] (J : Ideal S) :
    ∃ n : ℕ, 0 < n ∧ (J ^ n).IsPrincipal := by
  refine ⟨Nat.card (ClassGroup S), Nat.card_pos, ?_⟩
  by_cases hJ : J = 0
  · subst hJ
    rw [zero_pow (Nat.card_pos (α := ClassGroup S)).ne']
    exact bot_isPrincipal
  · have hmem : J ∈ (Ideal S)⁰ := mem_nonZeroDivisors_of_ne_zero hJ
    have hmem' : J ^ Nat.card (ClassGroup S) ∈ (Ideal S)⁰ := pow_mem hmem _
    rw [← ClassGroup.mk0_eq_one_iff hmem']
    have hcast : (⟨J ^ Nat.card (ClassGroup S), hmem'⟩ : (Ideal S)⁰)
        = (⟨J, hmem⟩ : (Ideal S)⁰) ^ Nat.card (ClassGroup S) := by
      exact Subtype.ext (by simp)
    rw [hcast, map_pow]
    exact pow_card_eq_one'

end ClassGroup

section Packaging

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Bézout by root extraction.**  A commutative domain `R` in which

* `dⁿ ∣ xⁿ` implies `d ∣ x` (`R` is root closed for divisibility), and
* for every pair `a, b` some positive power of `(a, b)` is an `n`-th power `(d)ⁿ` of a principal
  ideal

is a Bézout domain.  (For the ring of all algebraic integers, the second hypothesis comes from
finiteness of the class number of `ℚ(a, b)` together with the existence of `n`-th roots.) -/
theorem isBezout_of_rootClosed_of_exists_pow_span_pair
    (hroot : ∀ (x d : R) (n : ℕ), 0 < n → d ^ n ∣ x ^ n → d ∣ x)
    (hpow : ∀ a b : R, ∃ (n : ℕ) (d : R), 0 < n ∧
      (Ideal.span {a, b} : Ideal R) ^ n = (Ideal.span {d} : Ideal R) ^ n) :
    IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  obtain ⟨n, d, hn, hEq⟩ := hpow a b
  have hle : (Ideal.span {a, b} : Ideal R) ≤ Ideal.span {d} := by
    rw [Ideal.span_le]
    intro x hx
    have hxI : x ∈ (Ideal.span {a, b} : Ideal R) := Ideal.subset_span hx
    have hxn : x ^ n ∈ (Ideal.span {a, b} : Ideal R) ^ n := Ideal.pow_mem_pow hxI n
    rw [hEq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxn
    exact Ideal.mem_span_singleton.mpr (hroot x d n hn hxn)
  exact ⟨⟨d, Ideal.eq_span_singleton_of_pow_eq hn hle hEq⟩⟩

end Packaging

end DartLean
