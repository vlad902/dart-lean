module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_53.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_53.ZModNotLocalTwoPrimes
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

/-! # `R_53`: ring-property facts

Proofs of `P_m` facts about `R_53` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000053`.** -/
@[dart_ring_property]
theorem P_1_R_53 (prm : R_53.Param) : P_1 (R_53 prm) := by
  dsimp [P_1]
  infer_instance

end

section

/-- **`RING_000053` is not reduced (`PROP_000010`)**: DaRT's reason, verbatim, "if `p²` divides
`n`, then `n/p` is a nonzero nilpotent".  `n` is not squarefree, so some prime `p` has `p² ∣ n`
(`Nat.squarefree_iff_prime_squarefree`); writing `n = p² m`, the element `p * m` (i.e. `n / p`)
squares to `n * m ≡ 0` in `ZMod n`, and is nonzero because `0 < p * m < p² m = n`. -/
@[dart_ring_property]
theorem not_P_10_R_53 (prm : R_53.Param) : ¬ P_10 (R_53 prm) := by
  obtain ⟨p, hpp, hpdvd⟩ : ∃ p, p.Prime ∧ p * p ∣ prm.n := by
    by_contra hcon
    push Not at hcon
    exact prm.not_squarefree (Nat.squarefree_iff_prime_squarefree.mpr hcon)
  obtain ⟨m, hm⟩ := hpdvd
  have hp1 : 1 < p := hpp.one_lt
  have hn0 : 0 < prm.n := by have := prm.one_lt; omega
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact absurd (by rw [hm, h0, mul_zero]) hn0.ne'
    · exact h0
  have hppsq : p < p * p := by
    have h := (Nat.mul_lt_mul_right (show (0 : ℕ) < p by omega)).mpr hp1
    simpa using h
  have hlt : p * m < prm.n := by
    rw [hm]
    exact (Nat.mul_lt_mul_right hm0).mpr hppsq
  have hpm_pos : 0 < p * m := Nat.mul_pos (by omega) hm0
  intro hred
  change IsReduced (ZMod prm.n) at hred
  have hx0 : ((p * m : ℕ) : ZMod prm.n) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod prm.n) prm.n]
    intro hdvd
    have hle := Nat.le_of_dvd hpm_pos hdvd
    omega
  have hxnil : ((p * m : ℕ) : ZMod prm.n) * ((p * m : ℕ) : ZMod prm.n) = 0 := by
    rw [← Nat.cast_mul]
    have heq : p * m * (p * m) = prm.n * m := by rw [hm]; ring
    rw [heq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  exact hx0 (hred.eq_zero _ ⟨2, by rw [pow_two]; exact hxnil⟩)

end

section

/-- **`PROP_000023` (local) fails for `RING_000053`** (`ℤ/(n)`, `n` divisible by two distinct
primes and not squarefree): DaRT's reason *"by the Chinese Remainder Theorem, the ring decomposes
into more than one piece"*, two distinct prime divisors already sufficing
(`not_isLocalRing_zmod_of_two_primes`). -/
@[dart_ring_property]
theorem not_P_23_R_53 (prm : R_53.Param) : ¬ P_23 (R_53 prm) := by
  obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ := prm.two_primes
  change ¬ IsLocalRing (ZMod prm.n)
  exact not_isLocalRing_zmod_of_two_primes prm.one_lt hp hq hpq hpn hqn

end

section

/-- **`RING_000053` is finite (`PROP_000043`).**  `ℤ/(n)`, `n` divisible by two primes and by a
square. -/
@[dart_ring_property]
theorem P_43_R_53 (prm : R_53.Param) : P_43 (R_53 prm) := by
  dsimp [P_43, R_53]
  infer_instance

end

section

/-- **`RING_000053` is a (left) principal ideal ring (`PROP_000066`)**: DaRT's reason, verbatim,
"Quotient of a PID" — `ZMod prm.n` is the image of the surjective ring hom `ℤ → ZMod prm.n`
(`Int.cast`, `ZMod.intCast_surjective`), and `ℤ` is a PID.  DaRT's right side (`derived`) is not
proved by hand. -/
@[dart_ring_property]
theorem P_66_left_R_53 (prm : R_53.Param) : P_66.left (R_53 prm) := by
  change IsPrincipalIdealRing (ZMod prm.n)
  exact IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod prm.n)) ZMod.intCast_surjective

end

end DartLean
