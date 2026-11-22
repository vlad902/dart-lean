module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Divisibility.PIRFGC
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

namespace PIRLocal

variable {R : Type u} [CommRing R] [IsPrincipalIdealRing R]

/-- In a commutative PIR, if a prime `q` is killed by some `s ∉ p` then `q R_p = 0`. -/
theorem map_eq_bot_of_lt_maximal {q p m : Ideal R} [p.IsPrime] (hq : q.IsPrime) (hm : m.IsMaximal)
    (hpm : p ≤ m) (hqm : q ≤ m) (hne : q ≠ m) :
    q.map (algebraMap R (Localization.AtPrime p)) = ⊥ := by
  obtain ⟨s, hs, hsq⟩ := PIR.exists_smul_eq_zero_of_lt_maximal hq hm hqm hne
  rw [Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl]
  exact ⟨⟨s, fun h => hs (hpm h)⟩, hsq x hx⟩

/-- **A non-maximal prime of a commutative PIR has a field as localization.** -/
theorem isField_localization_of_not_isMaximal (p : Ideal R) [hp : p.IsPrime] (hpm : ¬ p.IsMaximal) :
    IsField (Localization.AtPrime p) := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hne : p ≠ m := fun h => hpm (h ▸ hm)
  rw [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
  exact map_eq_bot_of_lt_maximal hp hm hle hle hne

/-- **If `q ⊊ p` are primes of a commutative PIR, `R_p` is a domain.** -/
theorem isDomain_localization_of_lt (p : Ideal R) [hp : p.IsPrime] {q : Ideal R} (hq : q.IsPrime)
    (hqp : q < p) : IsDomain (Localization.AtPrime p) := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hne : q ≠ m := fun h => (lt_of_lt_of_le hqp hle).ne h
  have h0 := map_eq_bot_of_lt_maximal hq hm hle (hqp.le.trans hle) hne
  have hprime : (q.map (algebraMap R (Localization.AtPrime p))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ q hq
      (by rw [Ideal.primeCompl, Set.disjoint_left]; exact fun x hx hx' => hx (hqp.le hx'))
  rw [h0] at hprime
  exact IsDomain.of_bot_isPrime _

/-- **At a prime `p` of a commutative PIR, `R_p` is regular unless `p` is both maximal and
minimal.** -/
theorem isRegularLocalRing_localization (p : Ideal R) [hp : p.IsPrime]
    (h : ¬ (p.IsMaximal ∧ p ∈ minimalPrimes R)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsPrincipalIdealRing (Localization.AtPrime p) :=
    isPrincipalIdealRing_localization p.primeCompl inferInstance
  by_cases hpm : p.IsMaximal
  · have hmin : p ∉ minimalPrimes R := fun h' => h ⟨hpm, h'⟩
    obtain ⟨q, hqmin, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
    have hlt : q < p := lt_of_le_of_ne hqp fun h' => hmin (h' ▸ hqmin)
    have := isDomain_localization_of_lt p hqmin.1.1 hlt
    infer_instance
  · exact ExcellenceRulesBasic.isRegularLocalRing_of_isField
      (isField_localization_of_not_isMaximal p hpm)

/-- **A commutative principal ideal ring is J-1.** Its non-regular points are primes that are
both maximal and minimal: a finite set (`R` is Noetherian) of closed points. -/
theorem isOpen_regularLocus (R : Type u) [CommRing R] [IsPrincipalIdealRing R] :
    IsOpen (regularLocus R) := by
  set N : Set (PrimeSpectrum R) := (regularLocus R)ᶜ
  have hsub : N ⊆ {x | x.asIdeal ∈ minimalPrimes R} := fun x hx => by
    by_contra hmin
    exact hx (isRegularLocalRing_localization x.asIdeal fun h => hmin h.2)
  have hmax : ∀ x ∈ N, x.asIdeal.IsMaximal := fun x hx => by
    by_contra hm
    exact hx (isRegularLocalRing_localization x.asIdeal fun h => hm h.1)
  have hfin : N.Finite := by
    refine Set.Finite.subset ?_ hsub
    refine ((minimalPrimes.finite_of_isNoetherianRing R).preimage ?_)
    exact fun x _ y _ hxy => PrimeSpectrum.ext hxy
  have hclosed : IsClosed N := by
    rw [← Set.biUnion_of_singleton N]
    exact hfin.isClosed_biUnion fun x hx =>
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr (hmax x hx)
  simpa [N] using hclosed.isOpen_compl

end PIRLocal

/-- **T_100484** (not a DaRT `LOG` id; the proposed row is `T_100484/LOG.yaml`): *"ring is
commutative AND ring is principal ideal ring on the left `===>` ring is J-1."*

**Source.** O. Zariski, P. Samuel, *Commutative Algebra* I, Ch. IV §15, Theorem 33 (a commutative
PIR is a finite product of PIDs and special PIRs), from which the regular locus is a union of
clopen pieces.

**Proof here.** Not via the structure theorem: if `p` is not maximal, `R_p` is a field (a prime
strictly inside a maximal ideal `m` of a PIR is killed by some `s ∉ m`, `PIR.exists_smul_eq_zero_of_lt_maximal`);
if `p` is not minimal, `R_p` is a domain by the same lemma, hence a local PID, hence regular. So
the non-regular points are among the finitely many minimal primes that are maximal, a closed set.

**Commutativity is added.** `P_66` is not `commutative_only` while `P_141` is. **Strengthening.**
The original row has PIR on both sides; one side suffices. -/
@[dart_ring_theorem]
theorem T_100484 {R : Type u} [Ring R] (h : P_1 R ∧ P_66.left R) : P_141 R := by
  obtain ⟨hc, hpir⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsPrincipalIdealRing R := hpir
  exact ⟨hc', PIRLocal.isOpen_regularLocus R⟩

end DartLean
