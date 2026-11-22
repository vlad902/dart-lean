module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Rings.R_32.Def

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000032 = ℤ[x]/(x²-1)` is not normal (`PROP_000118`, **lacks**)

DART's reason is *"it is not regular at the prime `(2, x+1) = (2, x-1)`"*.  `P_118` asks that
the localization at **every** prime be an integrally closed **domain**, and at this particular
prime the *domain* half already fails — a strictly cheaper refutation than computing the
integral closure.

Indeed `𝔪 = (2, x-1)` is the kernel of `R_32 → 𝔽₂`, `p ↦ p(1) mod 2`, and it contains **both**
minimal primes: `(x-1)(x+1) = 0` while neither factor dies in `R_𝔪`.  Concretely, if
`s (x-1) = 0` in `R_32` then evaluating at `-1` gives `-2 s(-1) = 0`, so `s(-1) = 0`, and since
`2 ∣ s(1) - s(-1)` this forces `s(1)` even, i.e. `s ∈ 𝔪`; and if `s (x+1) = 0` then evaluating
at `1` gives `2 s(1) = 0`, so again `s ∈ 𝔪`.  So both classes are nonzero in `R_𝔪` and their
product is `0`. -/

/-- Reduction `R_32 → 𝔽₂`, `p ↦ p(1) mod 2`. -/
noncomputable def R_32_toF2 : R_32 →+* ZMod 2 :=
  (Int.castRingHom (ZMod 2)).comp (R_32_evalAt 1 (by norm_num))

@[simp] theorem R_32_toF2_mk (p : Polynomial ℤ) :
    R_32_toF2 (Ideal.Quotient.mk R_32_ideal p) = ((p.eval 1 : ℤ) : ZMod 2) := by
  simp [R_32_toF2, R_32_evalAt_mk]

theorem R_32_toF2_surjective : Function.Surjective R_32_toF2 :=
  (ZMod.intCast_surjective).comp (R_32_evalAt_surjective 1 (by norm_num))

/-- The maximal ideal `𝔪 = (2, x-1) = (2, x+1)`. -/
noncomputable def m_32 : Ideal R_32 := RingHom.ker R_32_toF2

theorem m_32_isMaximal : (m_32).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ R_32_toF2_surjective

instance : (m_32).IsPrime := m_32_isMaximal.isPrime

/-- The class of `x - 1`. -/
noncomputable def xm1_32 : R_32 := Ideal.Quotient.mk R_32_ideal (X - 1)

/-- The class of `x + 1`. -/
noncomputable def xp1_32 : R_32 := Ideal.Quotient.mk R_32_ideal (X + 1)

theorem xm1_mul_xp1_32 : xm1_32 * xp1_32 = 0 := by
  rw [xm1_32, xp1_32, ← map_mul]
  have heq : (X - 1 : Polynomial ℤ) * (X + 1) = X ^ 2 - 1 := by ring
  rw [heq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- An element of `R_32` killing `x - 1` lies in `𝔪`. -/
theorem mem_m_32_of_mul_xm1_eq_zero {s : R_32} (hs : s * xm1_32 = 0) : s ∈ m_32 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [xm1_32, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← R_32_ker_eq, RingHom.mem_ker,
    R_32_toPair_apply] at hs
  have h2 : (p * (X - 1)).eval (-1) = 0 := congrArg Prod.snd hs
  simp only [eval_mul, eval_sub, eval_X, eval_one] at h2
  have hp : p.eval (-1) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · omega
  have hdvd : (2 : ℤ) ∣ p.eval 1 - p.eval (-1) := by
    have hd := Polynomial.sub_dvd_eval_sub (1 : ℤ) (-1) p
    norm_num at hd
    exact hd
  rw [hp, sub_zero] at hdvd
  rw [m_32, RingHom.mem_ker, R_32_toF2_mk]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast hdvd)

/-- An element of `R_32` killing `x + 1` lies in `𝔪`. -/
theorem mem_m_32_of_mul_xp1_eq_zero {s : R_32} (hs : s * xp1_32 = 0) : s ∈ m_32 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [xp1_32, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← R_32_ker_eq, RingHom.mem_ker,
    R_32_toPair_apply] at hs
  have h1 : (p * (X + 1)).eval 1 = 0 := congrArg Prod.fst hs
  simp only [eval_mul, eval_add, eval_X, eval_one] at h1
  have hp : p.eval 1 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · omega
  rw [m_32, RingHom.mem_ker, R_32_toF2_mk, hp]
  simp

/-- The localization of `ℤ[x]/(x²-1)` at `𝔪 = (2, x-1)` is **not a domain**. -/
theorem not_isDomain_localization_m_32 : ¬ IsDomain (Localization.AtPrime m_32) := by
  intro _
  have hAB : algebraMap R_32 (Localization.AtPrime m_32) xm1_32 *
      algebraMap R_32 (Localization.AtPrime m_32) xp1_32 = 0 := by
    rw [← map_mul, xm1_mul_xp1_32, map_zero]
  have hA0 : algebraMap R_32 (Localization.AtPrime m_32) xm1_32 ≠ 0 := by
    intro hc
    obtain ⟨⟨s, hs⟩, hsz⟩ := (IsLocalization.map_eq_zero_iff (S := Localization.AtPrime m_32) m_32.primeCompl _).mp hc
    exact hs (mem_m_32_of_mul_xm1_eq_zero hsz)
  have hB0 : algebraMap R_32 (Localization.AtPrime m_32) xp1_32 ≠ 0 := by
    intro hc
    obtain ⟨⟨s, hs⟩, hsz⟩ := (IsLocalization.map_eq_zero_iff (S := Localization.AtPrime m_32) m_32.primeCompl _).mp hc
    exact hs (mem_m_32_of_mul_xp1_eq_zero hsz)
  rcases mul_eq_zero.mp hAB with h | h
  · exact hA0 h
  · exact hB0 h

/-- **`RING_000032` lacks `PROP_000118`.**  `P_118` is symmetric, so this covers the recorded
side. -/
@[dart_ring_property]
theorem not_P_118_R_32 : ¬ P_118 R_32 := by
  rintro ⟨hcomm, hnorm⟩
  exact not_isDomain_localization_m_32 (hnorm m_32).1

end DartLean
