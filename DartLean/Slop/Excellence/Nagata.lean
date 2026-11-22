module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky

@[expose] public section

/-!
# Nagata's criterion for factoriality

If `R` is a Noetherian domain, `x : R` is a prime element and the localization `R[1/x]` is a
unique factorization domain, then so is `R`.

This is [Nagata, *A remark on the unique factorization theorem*, J. Math. Soc. Japan 9 (1957)];
see also Matsumura, *Commutative Ring Theory*, Theorem 20.2, and
[Stacks, tag 0AFT](https://stacks.math.columbia.edu/tag/0AFT).

The proof is the usual one via Kaplansky's criterion
(`UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime`): a nonzero prime `Q` either
contains `x` — and then it contains the prime element `x` — or it survives in `R[1/x]`, where it
contains a prime element; clearing denominators and dividing out the largest power of `x`
produces a prime element of `R` lying in `Q`.
-/

namespace DartLean

namespace Nagata

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If `x` is prime and `x ∤ p`, then `x ^ k * a = p * c` forces `p ∣ a`: the powers of `x` on the
left can be cancelled one at a time against `c`. -/
theorem dvd_of_pow_mul_eq {x p : R} (hx : Prime x) (hp : ¬x ∣ p) :
    ∀ (k : ℕ) (a c : R), x ^ k * a = p * c → p ∣ a := by
  intro k
  induction k with
  | zero => intro a c h; exact ⟨c, by simpa using h⟩
  | succ k ih =>
    intro a c h
    have hxc : x ∣ c := by
      have hdvd : x ∣ p * c := ⟨x ^ k * a, by rw [← h]; ring⟩
      rcases hx.2.2 _ _ hdvd with h1 | h1
      · exact absurd h1 hp
      · exact h1
    obtain ⟨c', rfl⟩ := hxc
    refine ih a c' (mul_left_cancel₀ hx.ne_zero ?_)
    calc x * (x ^ k * a) = x ^ (k + 1) * a := by ring
      _ = p * (x * c') := h
      _ = x * (p * c') := by ring

variable (S : Type*) [CommRing S] [Algebra R S]

/-- **Nagata's criterion**: a Noetherian domain `R` in which some prime element `x` has
`R[1/x]` factorial is itself factorial. -/
@[stacks 0AFT]
theorem uniqueFactorizationMonoid_of_away [IsNoetherianRing R] {x : R} (hx : Prime x)
    [IsLocalization.Away x S] (hS : UniqueFactorizationMonoid S) :
    UniqueFactorizationMonoid R := by
  classical
  have hle : Submonoid.powers x ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hx.ne_zero
  have hinj : Function.Injective (algebraMap R S) := IsLocalization.injective S hle
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hle
  have : WfDvdMonoid R := IsNoetherianRing.wfDvdMonoid
  rw [UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime]
  intro Q hQ hQp
  by_cases hxQ : x ∈ Q
  · exact ⟨x, hxQ, hx⟩
  · -- `Q` is disjoint from the powers of `x`, so it survives in `S = R[1/x]`.
    have hdisj : Disjoint (Submonoid.powers x : Set R) (Q : Set R) := by
      rw [Set.disjoint_left]
      rintro y ⟨n, rfl⟩ hy
      exact hxQ (hQp.mem_of_pow_mem n hy)
    have hmapP : (Q.map (algebraMap R S)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) S Q hQp hdisj
    obtain ⟨q₀, hq₀Q, hq₀⟩ := Q.ne_bot_iff.mp hQ
    have hmapne : Q.map (algebraMap R S) ≠ ⊥ :=
      (Q.map (algebraMap R S)).ne_bot_iff.mpr
        ⟨algebraMap R S q₀, Ideal.mem_map_of_mem _ hq₀Q,
          fun h ↦ hq₀ (hinj (by simpa using h))⟩
    obtain ⟨π, hπmem, hπ⟩ :=
      (UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mp hS) _ hmapne hmapP
    obtain ⟨⟨⟨q, hqQ⟩, ⟨s, hs⟩⟩, hπq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers x) S).mp hπmem
    simp only at hπq
    -- `algebraMap q` is prime in `S`, being `π` times a unit.
    have hqprime : Prime (algebraMap R S q) := by
      refine Associated.prime ⟨(IsLocalization.map_units S ⟨s, hs⟩).unit, ?_⟩ hπ
      rw [IsUnit.unit_spec]
      exact hπq
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hqprime
    -- Divide out the largest power of `x`.
    obtain ⟨n, p, hxp, hqn⟩ := WfDvdMonoid.max_power_factor' hq0 hx.not_isUnit
    have hpQ : p ∈ Q := by
      have : x ^ n * p ∈ Q := hqn ▸ hqQ
      rcases hQp.mem_or_mem this with h | h
      · exact absurd (hQp.mem_of_pow_mem n h) hxQ
      · exact h
    have hpprime : Prime (algebraMap R S p) := by
      refine Associated.prime (Associated.symm
        ⟨((IsLocalization.map_units S ⟨x, Submonoid.mem_powers x⟩).pow n).unit, ?_⟩) hqprime
      rw [IsUnit.unit_spec, hqn, map_mul, map_pow]
      ring
    refine ⟨p, hpQ, ?_, ?_, ?_⟩
    · rintro rfl; simp at hpprime
    · intro hu
      exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ hpQ hu)
    · intro a b hab
      have : algebraMap R S p ∣ algebraMap R S a * algebraMap R S b := by
        rw [← map_mul]; exact map_dvd _ hab
      rcases hpprime.2.2 _ _ this with ⟨z, hz⟩ | ⟨z, hz⟩
      · left
        obtain ⟨⟨c, ⟨t, ht⟩⟩, hct⟩ := IsLocalization.surj (Submonoid.powers x) z
        obtain ⟨k, rfl⟩ := ht
        simp only at hct
        rw [map_pow] at hct
        refine dvd_of_pow_mul_eq hx hxp k a c (hinj ?_)
        simp only [map_mul, map_pow]
        rw [mul_comm ((algebraMap R S) x ^ k) _, hz, mul_assoc, hct]
      · right
        obtain ⟨⟨c, ⟨t, ht⟩⟩, hct⟩ := IsLocalization.surj (Submonoid.powers x) z
        obtain ⟨k, rfl⟩ := ht
        simp only at hct
        rw [map_pow] at hct
        refine dvd_of_pow_mul_eq hx hxp k b c (hinj ?_)
        simp only [map_mul, map_pow]
        rw [mul_comm ((algebraMap R S) x ^ k) _, hz, mul_assoc, hct]

end Nagata

end DartLean
