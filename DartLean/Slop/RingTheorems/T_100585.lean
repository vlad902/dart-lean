module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.RingProperties.P_157.Meta
public import DartLean.Slop.RingProperties.P_159.Meta
public import DartLean.Slop.RingTheorems.T_470
public import DartLean.Slop.RingTheorems.T_578
public import Mathlib.RingTheory.Noetherian.Nilpotent

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100585` — commutative ∧ Noetherian ∧ arithmetical ⟹ J-1 ∧ UGP

**Proof.**  Let `R` be commutative Noetherian with distributive ideal lattice (`P_159`).  For a
prime `p`, `R_p` is a Noetherian local ring whose ideals form a chain (Jensen; `Arithmetical`).

1. *Key lemma.*  In a Noetherian local chain ring `S`, every non-maximal prime `Q` is `0`: for
   `0 ≠ x ∈ Q`, Krull's intersection theorem gives `x ∉ 𝔪ⁿ` for some `n`, so `𝔪ⁿ ⊆ (x) ⊆ Q`
   and `𝔪 ⊆ Q`.  Consequently, if `P ⊊ 𝔪` in `R` (`P` prime, `𝔪` maximal), every `x ∈ P` is
   killed by some `s ∉ 𝔪`.
2. *J-1.*  If `R_p` is not regular then `p` is maximal (else `p ⊊ 𝔪` and `p R_p = 0`, so `R_p` is
   a field) and minimal (else `q ⊊ p` and `q R_p = 0` is prime, so `R_p` is a Noetherian chain
   domain, i.e. a Noetherian valuation ring, a PID, hence regular).  So the singular locus is a
   subset of the finitely many minimal primes that are maximal: a finite set of closed points,
   hence closed.
3. *UGP.*  Distinct minimal primes are comaximal (by 1., as for principal ideal rings), so the
   Chinese remainder theorem gives `R ≅ ∏ R ⧸ pᵢᵏ⁺¹` over the minimal primes (`nil(R)ᵏ = 0`).
   Each factor is Noetherian arithmetical with a prime `P` below every prime; by 1. it is local
   (if `P` is maximal; stable range 1, UGP by `T_470`) or a domain (UGP by `T_578`).  UGP passes
   to finite products (`MP_6_P_157`).

This is the argument of the structure theory of ZPI-rings (Zariski–Samuel, *Commutative Algebra*
I, Ch. IV §15; R. L. Mott, *Equivalent conditions for a ring to be a multiplication ring*, Canad.
J. Math. 16 (1964) 429–434), proved directly here.  No source stating "Noetherian arithmetical ⟹
J-1" or "⟹ UGP" was found in DaRT's publications, so the rows carry no citation.
Commutativity makes the Noetherian side immaterial; the theorem uses `P_64.left` (DaRT side 2).
-/

namespace T100585

/-- The ideal lattice of `R` is distributive (the body of `P_159`). -/
abbrev Distrib (R : Type u) [CommRing R] : Prop :=
  ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K

section Local

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]

/-- **In a Noetherian local chain ring every non-maximal prime is zero** (Krull intersection). -/
theorem eq_bot_of_isPrime_of_ne (htot : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I) {Q : Ideal S}
    (hQ : Q.IsPrime) (hne : Q ≠ maximalIdeal S) : Q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  by_contra hx0
  have hint : ⨅ n : ℕ, maximalIdeal S ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x ∉ maximalIdeal S ^ n := by
    by_contra h
    push Not at h
    have : x ∈ ⨅ n : ℕ, maximalIdeal S ^ n := Submodule.mem_iInf _ |>.mpr h
    rw [hint] at this
    exact hx0 this
  rcases htot (Ideal.span {x}) (maximalIdeal S ^ n) with h | h
  · exact hn (h (Ideal.mem_span_singleton_self x))
  · have hle : maximalIdeal S ^ n ≤ Q := h.trans ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    exact hne (le_antisymm (le_maximalIdeal hQ.ne_top) (hQ.le_of_pow_le hle))

/-- A Noetherian local chain domain is a regular local ring (a field or a DVR). -/
theorem isRegularLocalRing_of_total [IsDomain S] (htot : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I) :
    IsRegularLocalRing S := by
  have : ValuationRing S := ValuationRing.iff_ideal_total.mpr ⟨htot⟩
  infer_instance

end Local

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- Ideals of `R_p` form a chain when `R` is arithmetical. -/
theorem total_localization (hd : Distrib R) (p : Ideal R) [p.IsPrime] :
    ∀ I J : Ideal (Localization.AtPrime p), I ≤ J ∨ J ≤ I :=
  Arithmetical.total_of_isLocalRing (Arithmetical.distrib_of_isLocalization p.primeCompl hd)

/-- **Key lemma.**  If `P ⊊ m` (prime below maximal) in a Noetherian arithmetical ring, every
`x ∈ P` is killed by some `s ∉ m`. -/
theorem exists_mul_eq_zero_of_lt (hd : Distrib R) {P m : Ideal R} (hP : P.IsPrime)
    (hm : m.IsPrime) (hPm : P ≤ m) (hne : P ≠ m) {x : R} (hx : x ∈ P) :
    ∃ s ∉ m, s * x = 0 := by
  set S := Localization.AtPrime m
  have hdisj : Disjoint (m.primeCompl : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    intro a ha haP
    exact ha (hPm haP)
  have hQ : (P.map (algebraMap R S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl S P hP hdisj
  have hQne : P.map (algebraMap R S) ≠ maximalIdeal S := by
    intro h
    apply hne
    have h1 := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl S hP hdisj
    rw [h, Localization.AtPrime.under_maximalIdeal] at h1
    exact h1.symm
  have hbot := eq_bot_of_isPrime_of_ne (total_localization hd m) hQ hQne
  have hx0 : algebraMap R S x = 0 := by
    have : algebraMap R S x ∈ P.map (algebraMap R S) := Ideal.mem_map_of_mem _ hx
    rwa [hbot, Ideal.mem_bot] at this
  obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl S x).mp hx0
  exact ⟨s, hs, hsx⟩

/-- A non-maximal prime `P ≤ m` lies in every prime `Q ≤ m`. -/
theorem le_of_lt (hd : Distrib R) {P m Q : Ideal R} (hP : P.IsPrime) (hm : m.IsPrime)
    (hPm : P ≤ m) (hne : P ≠ m) (hQ : Q.IsPrime) (hQm : Q ≤ m) : P ≤ Q := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := exists_mul_eq_zero_of_lt hd hP hm hPm hne hx
  have : s * x ∈ Q := hsx.symm ▸ Q.zero_mem
  exact (hQ.mem_or_mem this).resolve_left fun h => hs (hQm h)

/-- **Distinct minimal primes of a Noetherian arithmetical ring are comaximal.** -/
theorem sup_eq_top_of_mem_minimalPrimes (hd : Distrib R) {p q : Ideal R}
    (hp : p ∈ minimalPrimes R) (hq : q ∈ minimalPrimes R) (hpq : p ≠ q) : p ⊔ q = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  have hpm : p ≤ m := le_sup_left.trans hle
  have hqm : q ≤ m := le_sup_right.trans hle
  by_cases hpm' : p = m
  · exact hpq (le_antisymm (hp.2 ⟨hq.1.1, bot_le⟩ (hpm' ▸ hqm)) (hpm' ▸ hqm))
  · have h1 : p ≤ q := le_of_lt hd hp.1.1 hm.isPrime hpm hpm' hq.1.1 hqm
    exact hpq (le_antisymm h1 (hq.2 ⟨hp.1.1, bot_le⟩ h1))

/-- **J-1**: a Noetherian arithmetical ring has open regular locus.  Its singular points are
minimal primes that are maximal. -/
theorem isOpen_regularLocus (hd : Distrib R) : IsOpen (regularLocus R) := by
  have hsub : (regularLocus R)ᶜ ⊆
      {p : PrimeSpectrum R | p.asIdeal ∈ minimalPrimes R ∧ p.asIdeal.IsMaximal} := by
    intro p hp
    have hp' : ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hp
    -- `p` is maximal
    have hmax : p.asIdeal.IsMaximal := by
      by_contra hmax
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
      have hne : p.asIdeal ≠ m := fun h => hmax (h ▸ hm)
      apply hp'
      refine ExcellenceRulesBasic.isRegularLocalRing_of_isField ((isField_iff_maximalIdeal_eq).mpr ?_)
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
      intro x hx
      obtain ⟨s, hs, hsx⟩ := exists_mul_eq_zero_of_lt hd p.isPrime hm.isPrime hle hne hx
      rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl]
      exact ⟨⟨s, fun h => hs (hle h)⟩, hsx⟩
    refine ⟨?_, hmax⟩
    by_contra hmin
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p.asIdeal)
    have hne : q ≠ p.asIdeal := fun h => hmin (h ▸ hq)
    set S := Localization.AtPrime p.asIdeal
    have hdisj : Disjoint (p.asIdeal.primeCompl : Set R) (q : Set R) := by
      rw [Set.disjoint_left]
      intro a ha haq
      exact ha (hqp haq)
    have hQ : (q.map (algebraMap R S)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint p.asIdeal.primeCompl S q hq.1.1 hdisj
    have hbot : q.map (algebraMap R S) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker]
      intro x hx
      obtain ⟨s, hs, hsx⟩ := exists_mul_eq_zero_of_lt hd hq.1.1 p.isPrime hqp hne hx
      rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl]
      exact ⟨⟨s, hs⟩, hsx⟩
    rw [hbot] at hQ
    have : IsDomain S := IsDomain.of_bot_isPrime S
    exact hp' (isRegularLocalRing_of_total (total_localization hd p.asIdeal))
  have hfin : (regularLocus R)ᶜ.Finite := by
    refine Set.Finite.subset ?_ (hsub.trans (by intro p hp; exact (show p ∈ PrimeSpectrum.asIdeal ⁻¹' minimalPrimes R from hp.1)))
    exact (minimalPrimes.finite_of_isNoetherianRing R).preimage
      (fun a _ b _ h => PrimeSpectrum.ext h)
  rw [← isClosed_compl_iff]
  have := hfin.isClosed_biUnion (f := fun p => ({p} : Set (PrimeSpectrum R))) fun p hp =>
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr (hsub hp).2
  rwa [Set.biUnion_of_singleton] at this

/-- A Noetherian arithmetical ring with a prime `P` contained in every prime is left UGP: it is
local or a domain. -/
theorem ugp_of_le_isPrime {A : Type u} [CommRing A] [IsNoetherianRing A] (hd : Distrib A)
    {P : Ideal A} (hP : P.IsPrime) (hle : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) : P_157.left A := by
  by_cases hmax : P.IsMaximal
  · have huniq : ∀ Q : Ideal A, Q.IsPrime → Q = P := fun Q hQ =>
      (hmax.eq_of_le hQ.ne_top (hle Q hQ)).symm
    have : IsLocalRing A :=
      IsLocalRing.of_unique_max_ideal ⟨P, hmax, fun Q hQ => huniq Q hQ.isPrime⟩
    exact (T_470 (p₂₇_iff_isStableRange1.mpr isStableRange1_of_isLocalRing)).1
  · have hbot : P = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hann : (⊥ : Ideal A).colon {x} = ⊤ := by
        by_contra hne
        obtain ⟨m, hm, hle'⟩ := Ideal.exists_le_maximal _ hne
        obtain ⟨s, hs, hsx⟩ := exists_mul_eq_zero_of_lt hd hP hm.isPrime (hle m hm.isPrime)
          (fun h => hmax (h ▸ hm)) hx
        exact hs (hle' (Submodule.mem_colon_singleton.mpr (by simpa using hsx)))
      have h1 : (1 : A) ∈ (⊥ : Ideal A).colon {x} := hann ▸ Submodule.mem_top
      simpa using Submodule.mem_colon_singleton.mp h1
    have : (⊥ : Ideal A).IsPrime := hbot ▸ hP
    have : IsDomain A := IsDomain.of_bot_isPrime A
    exact (T_578 (R := A) (show IsDomain A from inferInstance)).1

/-- **UGP**: a Noetherian arithmetical ring is a finite product of local rings and domains
(the ZPI structure), hence UGP. -/
theorem ugp (hd : Distrib R) : P_157.left R := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl _ => exact fun a b _ => ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  | inr _ =>
  have : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  obtain ⟨k, hk⟩ := IsNoetherianRing.isNilpotent_nilradical R
  let p : minimalPrimes R → Ideal R := fun i => i
  let f : minimalPrimes R → Ideal R := fun i => p i ^ (k + 1)
  have hcop : Pairwise (Function.onFun IsCoprime f) := fun i j hij =>
    (Ideal.isCoprime_iff_sup_eq.mpr (sup_eq_top_of_mem_minimalPrimes hd i.property j.property
      (fun h => hij (Subtype.ext h)))).pow
  have : Nonempty (minimalPrimes R) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ m)
    exact ⟨⟨p, hp⟩⟩
  have hbot : (⨅ i, f i) = ⊥ := by
    have h1 : (⨅ i, f i) = ∏ i, f i := by
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
        (fun i _ j _ hij => hcop hij)]
      simp
    have h3 : (∏ i, p i) ≤ nilradical R := by
      intro x hx
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.mpr fun q hq => ?_
      exact (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ ⟨q, hq⟩))) hx
    rw [eq_bot_iff, h1, Finset.prod_pow]
    calc (∏ i, p i) ^ (k + 1) ≤ nilradical R ^ (k + 1) := Ideal.pow_right_mono h3 _
      _ ≤ nilradical R ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
      _ = ⊥ := hk
  let e : R ≃+* ∀ i, R ⧸ f i := (RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotEquivOfEq hbot.symm).trans (Ideal.quotientInfRingEquivPiQuotient f hcop))
  refine P_157.well_defined e.symm (MP_6_P_157 (fun i => R ⧸ f i) fun i => ?_)
  have hpi : (p i).IsPrime := i.property.1.1
  have hker : f i ≤ p i := Ideal.pow_le_self (Nat.succ_ne_zero k)
  have hdi : Distrib (R ⧸ f i) :=
    ideal_distrib_of_surjective _ Ideal.Quotient.mk_surjective hd
  refine ugp_of_le_isPrime hdi (P := (p i).map (Ideal.Quotient.mk (f i)))
    (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hker))
    fun Q hQ => ?_
  rw [Ideal.map_le_iff_le_comap]
  have hQ' : (Q.comap (Ideal.Quotient.mk (f i))).IsPrime := Ideal.comap_isPrime _ _
  refine hQ'.le_of_pow_le (n := k + 1) fun x hx => ?_
  have hx0 : Ideal.Quotient.mk (f i) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  simp [hx0]

end T100585

variable {R : Type u} [Ring R]

/-- **T_100585**: *commutative ∧ Noetherian ∧ arithmetical ⟹ J-1* (`T_100585/LOG.yaml`). -/
@[dart_ring_theorem]
theorem T_100585 : P_1 R ∧ P_64.left R ∧ P_159 R → P_141 R := by
  rintro ⟨hc, hn, ⟨_, hd⟩⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  have : IsNoetherianRing R := hn
  exact ⟨hc, T100585.isOpen_regularLocus hd⟩

/-- **T_100585**, second row: *commutative ∧ Noetherian ∧ arithmetical ⟹ UGP (both sides)*
(`T_100585/LOG_2.yaml`). -/
@[dart_ring_theorem]
theorem T_100585_2 : P_1 R ∧ P_64.left R ∧ P_159 R → P_157.left R ∧ P_157.right R := by
  rintro ⟨hc, hn, ⟨_, hd⟩⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  have : IsNoetherianRing R := hn
  have h : P_157.left R := T100585.ugp hd
  exact ⟨h, RingProperty.right_of_isMulCommutative hc h⟩

end DartLean
