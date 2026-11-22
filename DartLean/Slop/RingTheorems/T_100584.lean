module

public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer
public import DartLean.Slop.RingTheorems.T_100398


@[expose] public section

universe u

namespace DartLean

/-! # `T_100584` — commutative ∧ arithmetical ∧ catenary ⟹ universally catenary

**Proof.**  `R` need not be a domain.
1. *Locally a chain ring.*  The ideal lattice of `R_q` is distributive
   (`Arithmetical.distrib_of_isLocalization`) and `R_q` is local, so any two principal ideals of
   `R_q` are comparable (`Arithmetical.mem_span_or_mem_span`); pulled back to `R` this is
   `UCPrufer.LocallyChain q` (`DartLean.locallyChain_of_distrib`).
2. *Catenary forces finite heights.*  Under `LocallyChain q` the primes below `q` form a chain, so
   there is a unique minimal prime `p ≤ q` and every chain of primes ending at `q` can be
   started at `p`.  The existence conjunct of `P_131` gives a saturated chain from `p` to `q`,
   and in a catenary order it bounds every chain from `p` to `q`
   (`IsCatenaryOrder.length_le_of_isSaturatedChain`).  So `ht q < ∞`
   (`T100584.height_ne_top`).
3. *Universal catenarity.*  A ring with all heights finite which is locally a chain ring is
   universally catenary (`UCPrufer.isUniversallyCatenaryRing_of_locallyChain_of_height_ne_top`:
   the grading `P ↦ ht(P ∩ R) + (N − trdeg_{κ(P ∩ R)} κ(P))` on `Spec A` of a finite-type
   `R`-algebra `A` is strictly monotone and jumps by one across covers).

**Literature.**  For a *domain* this is the universal catenarity of locally finite-dimensional
Prüfer domains (S. Malik, J. L. Mott, *Strong S-domains*, J. Pure Appl. Algebra 28 (1983) 249–264,
p. 256; A. Bouvier, M. Fontana, *The catenarian property of the polynomial rings over a Prüfer
domain*, Lecture Notes in Math. 1146 (1985) 340–354, Thm 1.2; both quoted in A. Bouvier,
D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*, Adv. Math. 72 (1988) 211–238,
p. 212).  Those statements assume a domain, which this rule does not, so the row carries no
citation; DaRT's publication list has no Bouvier/Dobbs/Fontana/Malik/Mott entry either.  The proof
here goes through the non-domain version directly and does not reduce to minimal primes.
-/

namespace T100584

open UCPrufer

variable {R : Type u} [CommRing R]

/-- **In a catenary ring that is locally a chain ring, every prime has finite height.**  The
primes below `x` form a chain with least element a minimal prime `p`; every chain ending at `x`
extends down to `p`, and the saturated chain from `p` to `x` (existence conjunct of
`IsCatenaryOrder`) bounds all of them. -/
theorem height_ne_top (hcat : IsCatenaryOrder (PrimeSpectrum R))
    (hval : ∀ q : Ideal R, q.IsPrime → LocallyChain q) (x : PrimeSpectrum R) :
    Order.height x ≠ ⊤ := by
  obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ x.asIdeal)
  have hpp : p.IsPrime := hp.1.1
  let P : PrimeSpectrum R := ⟨p, hpp⟩
  have hPx : P ≤ x := hpx
  obtain ⟨s, hs⟩ := hcat.1 P x hPx
  have hxv := hval x.asIdeal x.isPrime
  -- every prime below `x` lies above `P`
  have habove : ∀ y : PrimeSpectrum R, y ≤ x → P ≤ y := by
    intro y hy
    rcases le_total_of_locallyChain (a := y.asIdeal) (b := p) hxv hy hpx with h | h
    · exact (hp.2 ⟨y.isPrime, bot_le⟩ h : p ≤ y.asIdeal)
    · exact h
  refine ne_top_of_le_ne_top (b := (s.length : ℕ∞)) (ENat.natCast_ne_top _) ?_
  refine Order.height_le fun t ht => ?_
  have hhead : t.head ≤ x := ht ▸ t.head_le_last
  rcases (habove _ hhead).lt_or_eq with hlt | heq
  · have := hcat.length_le_of_isSaturatedChain hs (t.cons P hlt) (by simp) (by simp [ht])
    simp only [RelSeries.cons_length] at this
    exact_mod_cast (Nat.le_succ _).trans this
  · exact_mod_cast hcat.length_le_of_isSaturatedChain hs t heq.symm ht

/-- **An arithmetical catenary ring is universally catenary.** -/
theorem isUniversallyCatenaryRing
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    (hcat : IsCatenaryOrder (PrimeSpectrum R)) : IsUniversallyCatenaryRing R := by
  have hval : ∀ q : Ideal R, q.IsPrime → LocallyChain q := fun q _ => DartLean.locallyChain_of_distrib h q
  exact isUniversallyCatenaryRing_of_locallyChain_of_height_ne_top (height_ne_top hcat hval) hval

end T100584

/-- **T_100584** (not a DaRT `LOG` id; the proposed row is `T_100584/LOG.yaml`): *"ring is
commutative AND ring is arithmetical AND ring is catenary `===>` ring is universally catenary."*
See the module docstring for the proof and literature (no citation: the published theorems are
for domains). -/
@[dart_ring_theorem]
theorem T_100584 {R : Type u} [Ring R] (h : P_1 R ∧ P_159 R ∧ P_131 R) : P_132 R := by
  obtain ⟨hc, ⟨_, h159⟩, ⟨_, h131⟩⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc', T100584.isUniversallyCatenaryRing h159 h131⟩

end DartLean
