module

public import Mathlib.RingTheory.LocalRing.NonLocalRing
public import DartLean.Slop.Radicals.TopSimpleRefutations

@[expose] public section

namespace DartLean

/-! # `ZMod n` is not local when `n` has two distinct prime factors

Splitting `n = ordProj[p] n * ordCompl[p] n` (the maximal `p`-power factor and its complementary,
`p`-free, cofactor) is a coprime factorization for *any* `n ≠ 0`; if a second prime `q ≠ p`
also divides `n`, both factors exceed `1`, so `ZMod n ≃+* ZMod (ordProj[p] n) × ZMod (ordCompl[p] n)`
(`ZMod.chineseRemainder`) exhibits `ZMod n` as (isomorphic to) a product of two nontrivial rings,
which is never local (`IsLocalRing.not_isLocalRing_of_prod_of_nontrivial`). -/

theorem not_isLocalRing_zmod_of_two_primes {n p q : ℕ} (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ IsLocalRing (ZMod n) := by
  have hn0 : n ≠ 0 := by omega
  set a := ordProj[p] n with ha
  set b := ordCompl[p] n with hb
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpq_cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hn0).pow_left _
  have hcop_aq : a.Coprime q := by rw [ha]; exact hpq_cop.pow_left _
  have ha1 : 1 < a := by
    have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpn
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp.pos h1
  have hqa : ¬ q ∣ a := by
    intro hdvd
    have hg : q ∣ Nat.gcd a q := Nat.dvd_gcd hdvd dvd_rfl
    rw [Nat.Coprime] at hcop_aq
    rw [hcop_aq] at hg
    have := hq.one_lt
    exact absurd (Nat.le_of_dvd one_pos hg) (by omega)
  have hqb : q ∣ b := by
    have hqn' : q ∣ a * b := hab ▸ hqn
    rcases (Nat.Prime.dvd_mul hq).mp hqn' with h | h
    · exact absurd h hqa
    · exact h
  have hb0 : b ≠ 0 := by
    intro hb0'
    rw [hb0', mul_zero] at hab
    exact hn0 hab.symm
  have hb1 : 1 < b := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hqb)
  have : Fact (1 < a) := ⟨ha1⟩
  have : Fact (1 < b) := ⟨hb1⟩
  have hequiv : ZMod n ≃+* ZMod a × ZMod b := hab ▸ ZMod.chineseRemainder hcop
  exact TopSimple.not_isLocalRing_of_surjective hequiv.toRingHom hequiv.surjective
    (IsLocalRing.not_isLocalRing_of_prod_of_nontrivial (ZMod a) (ZMod b))

end DartLean
