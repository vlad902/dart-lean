module

public import DartLean.Slop.RingProperties.P_167.Def
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

/-! # Jacobson rings of dimension `≤ 1`, and torches

* `isJacobsonRing_of_krullDimLE_one`: a commutative ring with finitely many minimal primes,
  Krull dimension `≤ 1` and `J(R) = Nil(R)` is a Jacobson ring.
* `Torch.isMaximal_of_isJacobsonRing`: in a Jacobson torch every prime other than the unique
  minimal prime is maximal (so the Krull dimension is `≤ 1`). -/

universe u

namespace DartLean

section DimOne

variable {R : Type u} [CommRing R]

/-- **A commutative ring with finitely many minimal primes, Krull dimension `≤ 1` and
`J(R) = Nil(R)` is a Jacobson ring.**

Every prime is minimal or maximal; maximal primes are their own Jacobson radical.  Let `p` be
minimal and `y ∈ p.jacobson ∖ p`.  The finitely many other minimal primes are not contained in
`p`, so their intersection contains some `x ∉ p`.  Every maximal ideal contains a minimal prime:
either `p` (then it contains `y`) or another one (then it contains `x`).  So `x * y ∈ J(R)`,
which is nil, hence `x * y ∈ p` — impossible.

Both hypotheses beyond `J = Nil` matter: without finiteness, the ring of eventually constant
sequences in `ℚ` with eventual value in `ℤ_(2)` is reduced, one-dimensional and semiprimitive but
not Jacobson. -/
theorem isJacobsonRing_of_krullDimLE_one [Ring.KrullDimLE 1 R] (hfin : (minimalPrimes R).Finite)
    (hJ : ∀ x : R, x ∈ Ring.jacobson R → IsNilpotent x) : IsJacobsonRing R := by
  refine isJacobsonRing_iff_prime_eq.mpr fun p hp => ?_
  rcases Ring.krullDimLE_one_iff.mp ‹_› p hp with hmin | hmax
  swap
  · exact Ideal.jacobson_eq_self_of_isMaximal
  refine le_antisymm (fun y hy => ?_) Ideal.le_jacobson
  by_contra hyp
  set s : Finset (Ideal R) := (hfin.toFinset.erase p) with hs
  -- the other minimal primes are not below `p`
  have hnle : ¬ s.inf id ≤ p := by
    intro hle
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' (s := s) (f := id) hp).mp hle
    rw [hs, Finset.mem_erase, Set.Finite.mem_toFinset] at hq
    exact hq.1 (le_antisymm hqp (hmin.2 ⟨hq.2.1.1, bot_le⟩ hqp))
  obtain ⟨x, hx, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
  suffices hxy : x * y ∈ Ring.jacobson R by
    obtain ⟨n, hn⟩ := hJ _ hxy
    exact (hp.mem_or_mem (hp.mem_of_pow_mem n (hn ▸ p.zero_mem))).elim hxp hyp
  rw [← Ideal.jacobson_bot, Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨-, hM⟩
  obtain ⟨q, hq, hqM⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ M)
  by_cases hqp : q = p
  · subst hqp
    refine M.mul_mem_left x ?_
    rw [Ideal.jacobson, Ideal.mem_sInf] at hy
    exact hy ⟨hqM, hM⟩
  · refine M.mul_mem_right y (hqM ?_)
    have hqs : q ∈ s := by
      rw [hs, Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hqp, hq⟩
    exact (Finset.inf_le (f := id) hqs) hx

end DimOne

namespace Torch

variable {R : Type u} [CommRing R]

/-- In a Jacobson ring with a prime `P` below every prime such that every nonzero prime of
`R ⧸ P` lies in a unique maximal ideal, every prime other than `P` is maximal. -/
theorem isMaximal_of_isJacobsonRing [IsJacobsonRing R] {P : Ideal R} [P.IsPrime]
    (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (huniq : ∀ Q : Ideal (R ⧸ P), Q.IsPrime → Q ≠ ⊥ → ∃! m : Ideal (R ⧸ P), m.IsMaximal ∧ Q ≤ m)
    {Q : Ideal R} (hQ : Q.IsPrime) (hQP : Q ≠ P) : Q.IsMaximal := by
  have hPQ : P ≤ Q := hPmin Q hQ
  have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := by rwa [Ideal.mk_ker]
  have hQ' : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQ'0 : Q.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact fun h => hQP (le_antisymm h hPQ)
  obtain ⟨m, -, hm⟩ := huniq _ hQ' hQ'0
  -- every maximal ideal above `Q` is the pullback of `m`
  have key : ∀ N : Ideal R, N.IsMaximal → Q ≤ N → N = m.comap (Ideal.Quotient.mk P) := by
    intro N hN hQN
    have hkerN : RingHom.ker (Ideal.Quotient.mk P) ≤ N := by
      rw [Ideal.mk_ker]; exact hPQ.trans hQN
    have hcm : (N.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = N := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hkerN]
    have hNmax : (N.map (Ideal.Quotient.mk P)).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk P)
        Ideal.Quotient.mk_surjective hN with h | h
      · exact absurd (show N = ⊤ by rw [← hcm, h, Ideal.comap_top]) hN.ne_top
      · exact h
    rw [← hcm, hm _ ⟨hNmax, Ideal.map_mono hQN⟩]
  obtain ⟨N₀, hN₀, hQN₀⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  have hjac : Q.jacobson = Q := isJacobsonRing_iff_prime_eq.mp ‹_› Q hQ
  have hN₀le : N₀ ≤ Q := by
    rw [← hjac, Ideal.jacobson]
    refine le_sInf fun N ⟨hQN, hN⟩ => ?_
    rw [key N hN hQN, ← key N₀ hN₀ hQN₀]
  exact (le_antisymm hQN₀ hN₀le) ▸ hN₀

/-- A Jacobson torch has Krull dimension `≤ 1`: every prime is the unique minimal prime or is
maximal. -/
theorem krullDimLE_one_of_isJacobsonRing (h : IsTorch R) [IsJacobsonRing R] :
    Ring.KrullDimLE 1 R := by
  obtain ⟨-, ⟨P, hPp, hPmin, -, -, -, hhloc⟩, -, -⟩ := h
  refine Ring.KrullDimLE.mk₁ fun Q hQ => ?_
  by_cases hQP : Q = P
  · subst hQP
    exact Or.inl ⟨⟨hQ, bot_le⟩, fun J hJ _ => hPmin J hJ.1⟩
  · exact Or.inr (isMaximal_of_isJacobsonRing hPmin (fun Q hQ hQ0 => hhloc.2 Q hQ hQ0) hQ hQP)

/-- A torch has exactly one minimal prime, so finitely many. -/
theorem minimalPrimes_finite (h : IsTorch R) : (minimalPrimes R).Finite := by
  obtain ⟨-, ⟨P, hPp, hPmin, -⟩, -⟩ := h
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  exact le_antisymm (hQ.2 ⟨hPp, bot_le⟩ (hPmin Q hQ.1.1)) (hPmin Q hQ.1.1)

end Torch

end DartLean
