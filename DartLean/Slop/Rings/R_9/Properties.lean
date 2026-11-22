module

public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.Rings.R_9.Def
public import Mathlib.Tactic.LinearCombination
public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.Rings.R_9.CRT
public import DartLean.RingProperties.P_10.Def

@[expose] public section

/-! # `R_9`: ring-property facts

Proofs of `P_m` facts about `R_9` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `R_9 = ZMod n` (`n` squarefree, divisible by two primes) is **not** simple
(`PROP_000003`): for a prime `p ∣ n` with a distinct prime `q ∣ n`, `p < n`, so
`Ideal.span {p}` is a nonzero (`p ≠ 0` since `p < n`) proper (`p` is not coprime to `n`, since
`p ∣ n`) ideal. -/
@[dart_ring_property]
theorem not_P_3_R_9 (prm : R_9.Param) : ¬ P_3 (R_9 prm) := by
  intro hsimple
  have hsimple' : IsSimpleRing (R_9 prm) := hsimple
  rw [isSimpleRing_iff_isTwoSided_imp] at hsimple'
  obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ := prm.two_primes
  have hn0 : prm.n ≠ 0 := prm.squarefree.ne_zero
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpqn : p * q ∣ prm.n := hcop_pq.mul_dvd_of_dvd_of_dvd hpn hqn
  have hlt : p < prm.n := by
    have h1 : p * q ≤ prm.n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpqn
    have h2 : p < p * q := lt_mul_iff_one_lt_right hp.pos |>.mpr hq.one_lt
    omega
  rcases hsimple'.2 (Ideal.span {(p : R_9 prm)}) inferInstance with hbot | htop
  · have hp0 : (p : R_9 prm) = 0 := Ideal.span_singleton_eq_bot.mp hbot
    have hdvd : prm.n ∣ p := (ZMod.natCast_eq_zero_iff p prm.n).mp hp0
    exact absurd (Nat.le_of_dvd hp.pos hdvd) (not_le.mpr hlt)
  · have hpu : IsUnit (p : R_9 prm) := Ideal.span_singleton_eq_top.mp htop
    have hcop : Nat.Coprime p prm.n := (ZMod.isUnit_iff_coprime p prm.n).mp hpu
    exact absurd hpn ((Nat.Prime.coprime_iff_not_dvd hp).mp hcop)

end

section

/-- `R_9 = ZMod n` (`n` squarefree) is semisimple (`PROP_000005`): by CRT it is a finite product
of fields (`R_9.crtEquiv`), each of which is semisimple, and a finite product of semisimple
rings is semisimple. -/
@[dart_ring_property]
theorem P_5_R_9 (prm : R_9.Param) : P_5 (R_9 prm) := by
  have : ∀ p : prm.n.primeFactors, IsSemisimpleRing (ZMod (p : ℕ)) :=
    fun p => inferInstance
  exact RingEquiv.isSemisimpleRing (R_9.crtEquiv prm).symm

end

section

/-- **`RING_000009` is finite (`PROP_000043`).**  `ℤ/(n)` for a squarefree `n` with two prime
divisors. -/
@[dart_ring_property]
theorem P_43_R_9 (prm : R_9.Param) : P_43 (R_9 prm) := by
  dsimp [P_43, R_9]
  infer_instance

end

section

/-- `R_9 = ZMod n` (`n` squarefree, divisible by two primes) is **not** Boolean
(`PROP_000152`): `-1` is not idempotent, since a Boolean ring has characteristic dividing `2`
while `n ≥ 6` (two distinct prime factors) does not divide `2`. -/
@[dart_ring_property]
theorem not_P_152_R_9 (prm : R_9.Param) : ¬ P_152 (R_9 prm) := by
  intro h
  have hidem : (-1 : R_9 prm) * (-1) = -1 := (h (-1)).eq
  have heq : (1 : R_9 prm) = -1 := by
    rw [← hidem]
    ring
  have h2 : (2 : R_9 prm) = 0 := by linear_combination heq
  have hcharp : CharP (R_9 prm) prm.n := inferInstanceAs (CharP (ZMod prm.n) prm.n)
  have hdvd : prm.n ∣ 2 := (CharP.cast_eq_zero_iff (R_9 prm) prm.n 2).mp (by exact_mod_cast h2)
  obtain ⟨p, q, hp, hq, hpq, hpn, hqn⟩ := prm.two_primes
  have hn0 : prm.n ≠ 0 := prm.squarefree.ne_zero
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpqn : p * q ∣ prm.n := hcop_pq.mul_dvd_of_dvd_of_dvd hpn hqn
  have hpqle : p * q ≤ prm.n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpqn
  have h6 : 6 ≤ p * q := by
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · nlinarith [hp.two_le, hq.two_le, hlt]
    · nlinarith [hp.two_le, hq.two_le, hlt]
  have hn2 : prm.n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

end

/-- **`PROP_000010` (reduced) for `RING_000009`**. -/
@[dart_ring_property]
theorem P_10_R_9 (prm : R_9.Param) : P_10 (R_9 prm) :=
  isReduced_zmod.mpr (Or.inl prm.squarefree)

end DartLean
