module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

/-!
# A connected Noetherian ring whose localizations are domains is a domain

`isDomain_of_forall_isDomain_localization_of_connected`: let `R` be a nontrivial commutative
Noetherian ring such that `R_𝔭` is a domain for every prime `𝔭` (e.g. a normal ring), and whose only
idempotents are `0, 1`.  Then `R` is a domain.

Proof: `R` is reduced (reducedness is local).  Two distinct minimal primes cannot lie in a common
prime `𝔪`: both would equal the kernel of `R → R_𝔪`, which is prime because `R_𝔪` is a domain.  So for
a minimal prime `p` and `J = ⋂` of the other (finitely many) minimal primes, `p + J = R`, while
`p ∩ J` is the nilradical `= 0`.  Writing `1 = a + b`, `a ∈ p`, `b ∈ J` gives an idempotent `a`;
`a ≠ 1` as `p ≠ R`, so `a = 0`, `J = R` and `p = 0` is prime.

This is the classical "a Noetherian normal ring is a finite product of normal domains"
(Matsumura, *Commutative Ring Theory*, §9, text after Theorem 9.1, p. 64; Stacks 030C), in the connected
form.
-/

universe u

namespace DartLean

variable {R : Type u} [CommRing R]

/-- If `R_𝔪` is a domain, every minimal prime of `R` inside `𝔪` is the kernel of `R → R_𝔪`. -/
theorem eq_ker_of_mem_minimalPrimes_of_le (m : Ideal R) [m.IsPrime]
    [IsDomain (Localization.AtPrime m)] {p : Ideal R} (hp : p ∈ minimalPrimes R) (hpm : p ≤ m) :
    p = RingHom.ker (algebraMap R (Localization.AtPrime m)) := by
  have hK : (RingHom.ker (algebraMap R (Localization.AtPrime m))).IsPrime :=
    RingHom.ker_isPrime _
  have hKp : RingHom.ker (algebraMap R (Localization.AtPrime m)) ≤ p := by
    intro x hx
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff m.primeCompl] at hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := hx
    have hsp : s ∉ p := fun h => hs (hpm h)
    exact (hp.1.1.mem_or_mem (by rw [hsx]; exact p.zero_mem)).resolve_left hsp
  exact le_antisymm (hp.2 ⟨hK, bot_le⟩ hKp) hKp

/-- **A connected Noetherian ring all of whose localizations at primes are domains is a domain.** -/
theorem isDomain_of_forall_isDomain_localization_of_connected [IsNoetherianRing R] [Nontrivial R]
    (hloc : ∀ (p : Ideal R) [p.IsPrime], IsDomain (Localization.AtPrime p))
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : IsDomain R := by
  classical
  have hred : IsReduced R := by
    refine isReduced_ofLocalizationMaximal R fun J hJ => ?_
    have : J.IsPrime := hJ.isPrime
    have := hloc J
    infer_instance
  -- a minimal prime `p`
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ m)
  have hpP : p.IsPrime := hp.1.1
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  set T : Finset (Ideal R) := (hfin.sdiff (t := {p})).toFinset with hT
  set J : Ideal R := T.inf id with hJ
  -- `p + J = R`
  have hsup : p ⊔ J = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hMp : M.IsPrime := hM.isPrime
    obtain ⟨q, hqT, hqM⟩ := (hMp.inf_le' (s := T) (f := id)).mp (le_trans le_sup_right hle)
    rw [hT, Set.Finite.mem_toFinset] at hqT
    have := hloc M
    have h1 := eq_ker_of_mem_minimalPrimes_of_le M hp (le_trans le_sup_left hle)
    have h2 := eq_ker_of_mem_minimalPrimes_of_le M hqT.1 hqM
    exact hqT.2 (h2.trans h1.symm)
  -- `p ∩ J = 0`
  have hinf : ∀ x, x ∈ p → x ∈ J → x = 0 := by
    intro x hxp hxJ
    have hnil : x ∈ sInf (minimalPrimes R) := by
      rw [Submodule.mem_sInf]
      intro q hq
      by_cases hqp : q = p
      · exact hqp ▸ hxp
      · have hqT : q ∈ T := by
          rw [hT, Set.Finite.mem_toFinset]
          exact ⟨hq, hqp⟩
        exact Finset.inf_le (f := id) hqT hxJ
    have : x ∈ (⊥ : Ideal R).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact hnil
    exact IsReduced.eq_zero x this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ p ⊔ J)
  have hab0 : a * b = 0 := hinf _ (p.mul_mem_right b ha) (J.mul_mem_left a hb)
  have hidem : IsIdempotentElem a := by
    have : a = a * (a + b) := by rw [hab, mul_one]
    unfold IsIdempotentElem
    calc a * a = a * (a + b) := by rw [mul_add, hab0, add_zero]
      _ = a := this.symm
  rcases hconn a hidem with h0 | h1
  · subst h0
    have hb1 : b = 1 := by simpa using hab
    have hp0 : p = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot R).mpr
        (hinf x hx (by rw [show J = ⊤ from J.eq_top_of_isUnit_mem hb (hb1 ▸ isUnit_one)]; trivial))
    have : (⊥ : Ideal R).IsPrime := hp0 ▸ hpP
    exact IsDomain.of_bot_isPrime R
  · exact absurd (h1 ▸ ha) (hpP.ne_top ∘ (Ideal.eq_top_iff_one p).mpr)

end DartLean
