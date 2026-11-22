module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.Valuation.FGCWaist
public import DartLean.Slop.Dimension.JacobsonUCHelpers
public import DartLean.Slop.Distributive.Arithmetical

@[expose] public section

universe u

namespace DartLean

/-! # `T_100943` — Jacobson ∧ FGC ⟹ universally catenary

**Proof.**  Let `R` be a Jacobson FGC ring.
1. *Arithmetical.*  Every localization `R_m` is an almost maximal valuation ring
   (`IsFGCRing.isAlmostMaximalValuation_localization`: Gill's theorem, as in Shores–Wiegand,
   J. Algebra 32 (1974), Cor. 1.2), in particular uniserial, so `R` is arithmetical
   (`distrib_iff_forall_localization_total`).
2. *Every prime is minimal or maximal.*  Let `P` be a non-minimal prime and `Q ⊊ P` a minimal
   prime.  `R ⧸ Q` is an FGC domain (`IsFGCRing.quotient`), so each of its nonzero primes lies in
   a unique maximal ideal (Vámos, J. LMS (2) 16 (1977), Lemma 12,
   `IsFGCRing.existsUnique_maximal_of_isDomain`).  `R ⧸ Q` is Jacobson, so the nonzero prime
   `P ⧸ Q`, being the intersection of the maximal ideals above it, is maximal; hence so is `P`
   (`JacobsonUC.isMaximal_of_quotient`).  So `dim R ≤ 1`.
3. *Universal catenarity.*  A finite-dimensional ring that is locally a chain ring is
   universally catenary (`UCPrufer.isUniversallyCatenaryRing_of_locallyChain`), packaged as
   `JacobsonUC.isUniversallyCatenaryRing_of_distrib_of_minimal_or_maximal`.

This avoids Brandal's full classification (LNM 723, Main Thm 9.1) and the reduction to the reduced
quotients `R ⧸ Q`; `R` need not be reduced.  The proof shows more: a Jacobson FGC ring has Krull
dimension `≤ 1`.

**Literature.**  No published source states the rule (`citation: []`): we searched DaRT's
publications (Brandal, Vámos, Shores–Wiegand) and A. Bouvier, D. E. Dobbs, M. Fontana,
*Universally catenarian integral domains*, Adv. Math. 72 (1988) 211–238, whose theorems (e.g.
locally finite-dimensional Prüfer domains are universally catenarian) concern domains only.
-/

namespace T100943

open JacobsonUC

variable {R : Type u} [CommRing R]

/-- **In a Jacobson FGC ring every prime is minimal or maximal.** -/
theorem minimal_or_maximal [IsJacobsonRing R] (hR : IsFGCRing R) (P : Ideal R) (hP : P.IsPrime) :
    P ∈ minimalPrimes R ∨ P.IsMaximal := by
  by_cases hmin : P ∈ minimalPrimes R
  · exact Or.inl hmin
  right
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ P)
  have hQ' : Q ∈ minimalPrimes R := hQ
  have hQp : Q.IsPrime := hQ'.1.1
  refine isMaximal_of_quotient hP hQP (fun h => hmin (h ▸ hQ')) fun P' hP' hP'0 => ?_
  have : IsDomain (R ⧸ Q) := (Ideal.Quotient.isDomain_iff_prime Q).mpr hQp
  exact (hR.quotient Q).existsUnique_maximal_of_isDomain hP' hP'0

/-- **A Jacobson FGC ring is universally catenary.** -/
theorem isUniversallyCatenaryRing [IsJacobsonRing R] (hR : IsFGCRing R) :
    IsUniversallyCatenaryRing R :=
  isUniversallyCatenaryRing_of_distrib_of_minimal_or_maximal
    ((distrib_iff_forall_localization_total R).mpr fun m _ =>
      (hR.isAlmostMaximalValuation_localization m).1)
    (minimal_or_maximal hR)

end T100943

/-- **T_100943** (not a DaRT `LOG` id; the proposed row is `T_100943/LOG.yaml`): *"ring is
commutative AND ring is Jacobson AND ring is FGC `===>` ring is universally catenary."*  See the
module docstring for the proof (no citation: no published source found). -/
@[dart_ring_theorem]
theorem T_100943 {R : Type u} [Ring R] (h : P_1 R ∧ P_125 R ∧ P_168 R) : P_132 R := by
  obtain ⟨-, ⟨hc, hjac⟩, ⟨_, hfgc⟩⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsJacobsonRing R := hjac
  exact ⟨hc, T100943.isUniversallyCatenaryRing hfgc⟩

end DartLean
