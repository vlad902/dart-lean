module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

/-!
# Maximality of quadratic orders

Mathlib knows nothing about rings of integers of quadratic fields (there is no
`IsIntegrallyClosed` instance for `Zsqrtd d`, and no "squarefree discriminant ⟹ maximal order"
lemma anywhere).  This file supplies the missing input in a reusable form.

The main result is `DartLean.isIntegrallyClosed_of_quadratic`: a domain `A` which is free of
rank two over `ℤ` with basis `1, α`, where `α² = tα - n`, and which carries the conjugation
`σ : α ↦ t - α`, is integrally closed as soon as a purely arithmetic condition on `t, n` holds:
every pair of rationals `u, v` with `2u + vt ∈ ℤ` and `u² + uvt + v²n ∈ ℤ` has `u, v ∈ ℤ`.

The arithmetic condition is exactly the statement that the quadratic order `ℤ[α]` is the maximal
order; `Rat.den_sq_dvd_of_exists_intCast_eq` is the workhorse used to verify it in practice.
-/

namespace DartLean

open scoped Polynomial

/-! ### Denominator bounds for rationals -/

/-- If `k * v ^ 2` is an integer then the square of the denominator of `v` divides `k`.
This is the reduced-fraction step in every "the order is maximal" computation. -/
theorem Rat.den_sq_dvd_of_exists_intCast_eq (k : ℤ) (v : ℚ)
    (h : ∃ z : ℤ, (z : ℚ) = k * v ^ 2) : ((v.den : ℤ)) ^ 2 ∣ k := by
  obtain ⟨z, hz⟩ := h
  have hden : ((v.den : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero (R := ℚ)).mpr v.den_ne_zero
  have hnum : (v.num : ℚ) = v * (v.den : ℤ) := by
    push_cast
    rw [Rat.mul_den_eq_num]
  have key : z * ((v.den : ℤ)) ^ 2 = k * v.num ^ 2 := by
    have : ((z * ((v.den : ℤ)) ^ 2 : ℤ) : ℚ) = ((k * v.num ^ 2 : ℤ) : ℚ) := by
      push_cast
      push_cast at hnum
      rw [hnum]
      rw [show ((z : ℚ)) = k * v ^ 2 from hz]
      ring
    exact_mod_cast this
  have hdvd : ((v.den : ℤ)) ^ 2 ∣ k * v.num ^ 2 := ⟨z, by linarith⟩
  have hcop : IsCoprime ((v.den : ℤ)) v.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using v.reduced
  exact (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right hdvd

/-- A rational whose denominator is `1` is an integer. -/
theorem Rat.exists_intCast_eq_of_den_eq_one {v : ℚ} (h : v.den = 1) : ∃ z : ℤ, (z : ℚ) = v :=
  ⟨v.num, by rw [← Rat.num_div_den v, h]; simp⟩

/-! ### The rational-root step inside an abstract field -/

/-- If `x` in a characteristic-zero field is integral over `ℤ` and `m • x` is the integer `s`,
then `m ∣ s`.  (This is `IsIntegrallyClosed ℤ` transported into `K`.) -/
theorem int_dvd_of_isIntegral {K : Type*} [Field K] [CharZero K] [Algebra ℤ K] {x : K}
    (hx : IsIntegral ℤ x) {m s : ℤ} (hm : m ≠ 0) (h : (m : K) * x = (s : K)) : m ∣ s := by
  have hmK : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmQ : ((m : ℚ)) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hxeq : algebraMap ℚ K ((s : ℚ) / (m : ℚ)) = x := by
    rw [map_div₀]
    simp only [map_intCast]
    field_simp
    linear_combination -h
  have hint : IsIntegral ℤ ((s : ℚ) / (m : ℚ)) := by
    obtain ⟨f, hfm, hf⟩ := hx
    refine ⟨f, hfm, ?_⟩
    apply (algebraMap ℚ K).injective
    rw [map_zero, Polynomial.hom_eval₂, hxeq,
      show (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K from RingHom.ext_int _ _]
    exact hf
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ)).mp hint
  refine ⟨z, ?_⟩
  have : ((s : ℚ)) = (m : ℚ) * (z : ℚ) := by
    rw [show ((z : ℚ)) = (algebraMap ℤ ℚ) z from rfl, hz]
    field_simp
  exact_mod_cast this

/-! ### Reducing the arithmetic condition -/

/-- The "trace" and "norm" of `u + vα` are integers only if `den v ^ 2` divides the discriminant
`t² - 4n`.  (`(2u + vt)² - 4(u² + uvt + v²n) = v²(t² - 4n)`.) -/
theorem quadratic_den_sq_dvd {t n : ℤ} {u v : ℚ}
    (hs : ∃ z : ℤ, (z : ℚ) = 2 * u + v * (t : ℚ))
    (hN : ∃ z : ℤ, (z : ℚ) = u ^ 2 + u * v * (t : ℚ) + v ^ 2 * (n : ℚ)) :
    ((v.den : ℤ)) ^ 2 ∣ (t ^ 2 - 4 * n) := by
  obtain ⟨z1, h1⟩ := hs
  obtain ⟨z2, h2⟩ := hN
  refine Rat.den_sq_dvd_of_exists_intCast_eq _ v ⟨z1 ^ 2 - 4 * z2, ?_⟩
  push_cast
  rw [h1, h2]
  ring

/-- Once the `α`-coordinate is known to be an integer, so is the rational coordinate: this is the
"`2u ∈ ℤ` and `u² + uvt ∈ ℤ` force `u ∈ ℤ`" step, which is pure parity. -/
theorem quadratic_arith_of_den_eq_one {t n : ℤ}
    (hden : ∀ u v : ℚ, (∃ z : ℤ, (z : ℚ) = 2 * u + v * (t : ℚ)) →
      (∃ z : ℤ, (z : ℚ) = u ^ 2 + u * v * (t : ℚ) + v ^ 2 * (n : ℚ)) → v.den = 1) :
    ∀ u v : ℚ, (∃ z : ℤ, (z : ℚ) = 2 * u + v * (t : ℚ)) →
      (∃ z : ℤ, (z : ℚ) = u ^ 2 + u * v * (t : ℚ) + v ^ 2 * (n : ℚ)) →
      (∃ z : ℤ, (z : ℚ) = u) ∧ (∃ z : ℤ, (z : ℚ) = v) := by
  intro u v hs hN
  obtain ⟨c, hc⟩ := Rat.exists_intCast_eq_of_den_eq_one (hden u v hs hN)
  obtain ⟨z1, h1⟩ := hs
  obtain ⟨z2, h2⟩ := hN
  refine ⟨?_, ⟨c, hc⟩⟩
  have hau : ((z1 - c * t : ℤ) : ℚ) = 2 * u := by
    push_cast
    rw [h1, hc]
    ring
  have h4 : (z1 - c * t) ^ 2 + 2 * (z1 - c * t) * c * t + 4 * c ^ 2 * n = 4 * z2 := by
    have hq : (((z1 - c * t) ^ 2 + 2 * (z1 - c * t) * c * t + 4 * c ^ 2 * n : ℤ) : ℚ)
        = ((4 * z2 : ℤ) : ℚ) := by
      push_cast
      push_cast at hau
      rw [hau, hc, h2]
      ring
    exact_mod_cast hq
  have h2a : (2 : ℤ) ∣ (z1 - c * t) ^ 2 :=
    ⟨2 * z2 - (z1 - c * t) * c * t - 2 * c ^ 2 * n, by linarith⟩
  obtain ⟨b, hb⟩ := Int.prime_two.dvd_of_dvd_pow h2a
  refine ⟨b, ?_⟩
  rw [hb] at hau
  push_cast at hau
  linarith

/-- **Squarefree discriminant ⟹ maximal order.**  If `t² - 4n` is squarefree then the arithmetic
condition of `isIntegrallyClosed_of_quadratic` holds. -/
theorem quadratic_arith_of_squarefree {t n : ℤ} (hsq : Squarefree (t ^ 2 - 4 * n)) :
    ∀ u v : ℚ, (∃ z : ℤ, (z : ℚ) = 2 * u + v * (t : ℚ)) →
      (∃ z : ℤ, (z : ℚ) = u ^ 2 + u * v * (t : ℚ) + v ^ 2 * (n : ℚ)) →
      (∃ z : ℤ, (z : ℚ) = u) ∧ (∃ z : ℤ, (z : ℚ) = v) := by
  refine quadratic_arith_of_den_eq_one (fun u v hs hN => ?_)
  have h := quadratic_den_sq_dvd hs hN
  have hu : IsUnit ((v.den : ℤ)) := hsq _ (by rw [← sq]; exact h)
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-! ### The main criterion -/

/-- **A quadratic order satisfying the arithmetic maximality condition is integrally closed.**

`A` is a domain, free of rank two over `ℤ` with `ℤ`-basis `1, α` (`hgen`, `hindep`), where
`α² = tα - n` (`hα`), equipped with the conjugation `σ` sending `α` to `t - α` (`hσ`).
Then `A` is integrally closed as soon as (`harith`) every pair `u, v : ℚ` whose "trace"
`2u + vt` and "norm" `u² + uvt + v²n` are integers already has `u, v ∈ ℤ`. -/
theorem isIntegrallyClosed_of_quadratic
    {A : Type*} [CommRing A] [IsDomain A] [Algebra.IsIntegral ℤ A]
    {t n : ℤ} (α : A) (σ : A →+* A)
    (hα : α * α = (t : A) * α - (n : A))
    (hσ : σ α = (t : A) - α)
    (hgen : ∀ a : A, ∃ p q : ℤ, a = (p : A) + (q : A) * α)
    (hindep : ∀ p q : ℤ, (p : A) + (q : A) * α = 0 → p = 0 ∧ q = 0)
    (harith : ∀ u v : ℚ, (∃ z : ℤ, (z : ℚ) = 2 * u + v * (t : ℚ)) →
        (∃ z : ℤ, (z : ℚ) = u ^ 2 + u * v * (t : ℚ) + v ^ 2 * (n : ℚ)) →
        (∃ z : ℤ, (z : ℚ) = u) ∧ (∃ z : ℤ, (z : ℚ) = v)) :
    IsIntegrallyClosed A := by
  -- `σ` fixes `ℤ` and is an involution, hence injective.
  have hsfix : ∀ z : ℤ, σ ((z : A)) = (z : A) := fun z => map_intCast σ z
  have hsapp : ∀ p q : ℤ, σ ((p : A) + (q : A) * α) = (p : A) + (q : A) * ((t : A) - α) := by
    intro p q
    rw [map_add, map_mul, hsfix, hsfix, hσ]
  have hss : ∀ a : A, σ (σ a) = a := by
    intro a
    obtain ⟨p, q, rfl⟩ := hgen a
    rw [hsapp, map_add, map_mul, hsfix, hsfix, map_sub, hsfix, hσ]
    ring
  have hsinj : Function.Injective σ := Function.LeftInverse.injective hss
  -- `ℤ ↪ A`.
  have hZinj : Function.Injective ((↑) : ℤ → A) := by
    intro a b hab
    have h := (hindep (a - b) 0 (by push_cast; rw [hab]; ring)).1
    omega
  have : CharZero A := ⟨fun a b hab => by
    have h : ((a : ℤ) : A) = ((b : ℤ) : A) := by push_cast; exact_mod_cast hab
    exact_mod_cast hZinj h⟩
  have hKchar : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  -- Norms of elements of `A` are integers.
  have hnorm : ∀ b : A, ∃ N : ℤ, b * σ b = (N : A) := by
    intro b
    obtain ⟨p, q, rfl⟩ := hgen b
    refine ⟨p ^ 2 + p * q * t + q ^ 2 * n, ?_⟩
    rw [hsapp]
    push_cast
    linear_combination (-((q : A) ^ 2)) * hα
  -- Extend `σ` to the fraction field.
  have hunit : ∀ y : nonZeroDivisors A,
      IsUnit (((algebraMap A (FractionRing A)).comp σ) y) := by
    intro y
    have hy : (y : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.property
    have : σ (y : A) ≠ 0 := fun h => hy (hsinj (by simpa using h))
    refine isUnit_iff_ne_zero.mpr ?_
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr this
  set σK : FractionRing A →+* FractionRing A := IsLocalization.lift hunit with hσKdef
  have hσKa : ∀ a : A, σK (algebraMap A (FractionRing A) a)
      = algebraMap A (FractionRing A) (σ a) := fun a => IsLocalization.lift_eq _ a
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hxA
  have hx : IsIntegral ℤ x := isIntegral_trans x hxA
  have hsx : IsIntegral ℤ (σK x) := by
    obtain ⟨f, hfm, hf⟩ := hx
    refine ⟨f, hfm, ?_⟩
    have h := congrArg σK hf
    rw [map_zero, Polynomial.hom_eval₂] at h
    rwa [show σK.comp (algebraMap ℤ (FractionRing A)) = algebraMap ℤ (FractionRing A) from
      RingHom.ext_int _ _] at h
  -- Write `x` with an integer denominator.
  obtain ⟨c, b, hb, hxeq⟩ := IsFractionRing.div_surjective (A := A) x
  have hb0 : algebraMap A (FractionRing A) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hbx : algebraMap A (FractionRing A) b * x = algebraMap A (FractionRing A) c := by
    rw [← hxeq]; field_simp
  obtain ⟨N, hN⟩ := hnorm b
  have hN0 : N ≠ 0 := by
    intro h
    rw [h] at hN
    push_cast at hN
    have hbne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    rcases mul_eq_zero.mp hN with h' | h'
    · exact hbne h'
    · exact hbne (hsinj (by simpa using h'))
  have hNK : ((N : ℤ) : FractionRing A) ≠ 0 := by
    have := hKchar
    exact_mod_cast Int.cast_ne_zero.mpr hN0
  have hmx : ((N : ℤ) : FractionRing A) * x = algebraMap A (FractionRing A) (c * σ b) := by
    have h1 : algebraMap A (FractionRing A) (b * σ b) * x
        = algebraMap A (FractionRing A) (c * σ b) := by
      rw [map_mul, map_mul]
      rw [show algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) (σ b) * x
        = algebraMap A (FractionRing A) b * x * algebraMap A (FractionRing A) (σ b) by ring, hbx]
    rwa [hN, map_intCast] at h1
  obtain ⟨p, q, hpq⟩ := hgen (c * σ b)
  rw [hpq] at hmx
  -- trace and norm of `x`
  have hmsx : ((N : ℤ) : FractionRing A) * σK x
      = algebraMap A (FractionRing A) ((p : A) + (q : A) * ((t : A) - α)) := by
    have := congrArg σK hmx
    rwa [map_mul, map_intCast, hσKa, hsapp] at this
  have htr : ((N : ℤ) : FractionRing A) * (x + σK x) = (((2 * p + q * t : ℤ)) : FractionRing A) := by
    rw [mul_add, hmx, hmsx, ← map_add]
    rw [show ((p : A) + (q : A) * α) + ((p : A) + (q : A) * ((t : A) - α))
      = (((2 * p + q * t : ℤ)) : A) by push_cast; ring]
    rw [map_intCast]
  have hnr : (((N ^ 2 : ℤ)) : FractionRing A) * (x * σK x)
      = (((p ^ 2 + p * q * t + q ^ 2 * n : ℤ)) : FractionRing A) := by
    have h2 : (((N : ℤ) : FractionRing A) * x) * (((N : ℤ) : FractionRing A) * σK x)
        = algebraMap A (FractionRing A) (((p : A) + (q : A) * α)
          * ((p : A) + (q : A) * ((t : A) - α))) := by
      rw [hmx, hmsx, map_mul]
    rw [show ((p : A) + (q : A) * α) * ((p : A) + (q : A) * ((t : A) - α))
      = (((p ^ 2 + p * q * t + q ^ 2 * n : ℤ)) : A) by
        push_cast; linear_combination (-((q : A) ^ 2)) * hα] at h2
    rw [map_intCast] at h2
    push_cast
    push_cast at h2
    linear_combination h2
  -- rational-root step
  have hdvd1 : N ∣ 2 * p + q * t := int_dvd_of_isIntegral (hx.add hsx) hN0 htr
  have hdvd2 : N ^ 2 ∣ p ^ 2 + p * q * t + q ^ 2 * n :=
    int_dvd_of_isIntegral (hx.mul hsx) (pow_ne_zero 2 hN0) hnr
  -- arithmetic
  have hNQ : ((N : ℚ)) ≠ 0 := Int.cast_ne_zero.mpr hN0
  obtain ⟨hu, hv⟩ := harith ((p : ℚ) / (N : ℚ)) ((q : ℚ) / (N : ℚ))
    (by
      obtain ⟨z, hz⟩ := hdvd1
      refine ⟨z, ?_⟩
      have hzQ : 2 * (p : ℚ) + (q : ℚ) * (t : ℚ) = (N : ℚ) * (z : ℚ) := by exact_mod_cast hz
      field_simp
      linear_combination -hzQ)
    (by
      obtain ⟨z, hz⟩ := hdvd2
      refine ⟨z, ?_⟩
      have hzQ : (p : ℚ) ^ 2 + (p : ℚ) * (q : ℚ) * (t : ℚ) + (q : ℚ) ^ 2 * (n : ℚ)
          = (N : ℚ) ^ 2 * (z : ℚ) := by exact_mod_cast hz
      field_simp
      linear_combination -hzQ)
  obtain ⟨p₀, hp₀⟩ := hu
  obtain ⟨q₀, hq₀⟩ := hv
  have hpN : p = N * p₀ := by
    have h : ((p : ℚ)) = (N : ℚ) * (p₀ : ℚ) := by
      field_simp at hp₀
      linarith [hp₀]
    exact_mod_cast h
  have hqN : q = N * q₀ := by
    have h : ((q : ℚ)) = (N : ℚ) * (q₀ : ℚ) := by
      field_simp at hq₀
      linarith [hq₀]
    exact_mod_cast h
  refine ⟨(p₀ : A) + (q₀ : A) * α, ?_⟩
  have : ((N : ℤ) : FractionRing A) * x
      = ((N : ℤ) : FractionRing A) * algebraMap A (FractionRing A) ((p₀ : A) + (q₀ : A) * α) := by
    rw [hmx, hpN, hqN]
    rw [show (((N * p₀ : ℤ)) : A) + (((N * q₀ : ℤ)) : A) * α
      = ((N : ℤ) : A) * (((p₀ : ℤ) : A) + ((q₀ : ℤ) : A) * α) by push_cast; ring]
    rw [map_mul, map_intCast]
  exact (mul_left_cancel₀ hNK this).symm

end DartLean
