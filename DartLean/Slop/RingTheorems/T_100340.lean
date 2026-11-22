module

public import DartLean.Slop.Socle.MarkovMaxPIPiRegular
public import DartLean.Slop.Socle.MarkovMaxPICoreLocal
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.RingTheorems.T_125

@[expose] public section

universe u

namespace DartLean

/-! # `T_100340` — PI rings: π-regular ⟺ strongly π-regular

**Citation** (`T_100340/CITE.yaml`): P. V. Danchev and J. Šter, *Generalizing π-regular rings*,
Taiwanese J. Math. **19** (2015), no. 6, 1577–1592, **Corollary 3.18**: a PI ring is π-regular
iff it is strongly π-regular.

**Proof.**  `⟸` is `T_125`.  `⟹` avoids Danchev–Šter's route: every prime factor `R ⧸ P` of a
π-regular PI ring is prime, π-regular and PI, hence simple Artinian
(`MarkovMaxPI.primesSimple_of_P_46`, `MarkovMaxPI.P_4_of_primesSimple`), hence strongly
π-regular; J. W. Fisher and R. L. Snider, *On the von Neumann regularity of rings with regular
prime factor rings*, Pacific J. Math. **54** (1974) 135–144, Theorem 2.1
(`FisherSnider.P_45_of_forall_isPrimeIdeal`) lifts this to `R`.

**Generalization.**  None over the entry (it removes the semiprime hypothesis of the
`P_45`/`P_46` part of `T_100100`/`T_100101`).  DaRT's `PROP_000051` (an identity with a
coefficient `1` on a word of maximal length) is a special case of Danchev–Šter's PI hypothesis
(some coefficient invertible), so the encoded rule is implied by theirs. -/

variable {R : Type u} [Ring R]

/-- **T_100340**: a PI ring (`PROP_000051`) is π-regular (`PROP_000046`) iff it is strongly
π-regular (`PROP_000045`). -/
@[dart_ring_theorem]
theorem T_100340 :
    P_51 R ∧ P_46 R ↔ P_51 R ∧ P_45 R :=
  and_congr_right_iff.mpr fun hPI => by
  refine ⟨fun h46 => ?_, T_125⟩
  have hps := MarkovMaxPI.primesSimple_of_P_46 h46 hPI
  refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hP => ?_
  obtain ⟨hnt, h9⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
  obtain ⟨-, hart⟩ := MarkovMaxPI.P_4_of_primesSimple hps hPI P.ringCon.mk'
    P.ringCon.mk'_surjective h9
  exact (MarkovMaxPICore.P_148_left_and_P_45_of_isArtinianRing (A := P.ringCon.Quotient)).2

end DartLean
