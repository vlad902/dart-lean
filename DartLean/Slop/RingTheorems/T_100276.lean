module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Divisibility.PIRFGC
public import DartLean.Slop.RingProperties.P_157.Meta
public import DartLean.Slop.RingTheorems.T_470
public import DartLean.Slop.RingTheorems.T_578
public import DartLean.Slop.Regular.StableRange

@[expose] public section

universe u

namespace DartLean

/-! # `T_100276` — a commutative principal ideal ring has the unique generator property

**Citation** (`T_100276/CITE.yaml`): I. Kaplansky, *Elementary divisors and modules*, Trans.
Amer. Math. Soc. 66 (1949) 464–491, Section 2, remark following Lemma 2.1 (p. 466): commutative
principal ideal rings have the unique generator property.

**Statement.**  The entry has `principal ideal ring (both sides)` as hypothesis; for a commutative
ring the two sides coincide, so `T_100276` assumes only `P_66.left`.  This is the same rule up to
DaRT's own `commutative ⟹ (left ⟺ right)` bookkeeping, not a mathematical strengthening.

Proof: the Zariski–Samuel structure theorem as in `PIRFGC.isFGCRing_of_isPrincipalIdealRing`:
`R ≅ ∏ᵢ R ⧸ pᵢᵏ⁺¹` over the (finitely many, pairwise comaximal) minimal primes.  Each factor has a
prime below every prime, so it is either a principal ideal domain (UGP by `T_578`) or local
(stable range 1, so UGP by `T_470`).  UGP passes to products (`MP_6_P_157`) and along ring
isomorphisms. -/

namespace T100276

/-- A commutative principal ideal ring with a prime contained in every prime is left UGP: it is
local or a domain. -/
theorem ugp_of_le_isPrime {A : Type u} [CommRing A] [IsPrincipalIdealRing A] {P : Ideal A}
    (hP : P.IsPrime) (hle : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) : P_157.left A := by
  by_cases hmax : P.IsMaximal
  · have huniq : ∀ Q : Ideal A, Q.IsPrime → Q = P := fun Q hQ =>
      (hmax.eq_of_le hQ.ne_top (hle Q hQ)).symm
    have : IsLocalRing A :=
      IsLocalRing.of_unique_max_ideal ⟨P, hmax, fun Q hQ => huniq Q hQ.isPrime⟩
    exact (T_470 (p₂₇_iff_isStableRange1.mpr isStableRange1_of_isLocalRing)).1
  · have hann : Submodule.annihilator P = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle'⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨s, hs, hsP⟩ := PIR.exists_smul_eq_zero_of_lt_maximal hP hm (hle m hm.isPrime)
        (fun h => hmax (h ▸ hm))
      exact hs (hle' (Submodule.mem_annihilator.mpr fun x hx => hsP x hx))
    have hbot : P = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have h1 : (1 : A) ∈ Submodule.annihilator P := hann ▸ Submodule.mem_top
      simpa using Submodule.mem_annihilator.mp h1 x hx
    have : (⊥ : Ideal A).IsPrime := hbot ▸ hP
    have : IsDomain A := IsDomain.of_bot_isPrime A
    exact (T_578 (R := A) (show IsDomain A from inferInstance)).1

/-- **Kaplansky**: a commutative principal ideal ring is UGP. -/
theorem ugp_of_isPrincipalIdealRing (R : Type u) [CommRing R] [IsPrincipalIdealRing R] :
    P_157.left R := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl _ => exact fun a b _ => ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  | inr _ =>
  have : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  have : Nonempty (minimalPrimes R) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ m)
    exact ⟨⟨p, hp⟩⟩
  obtain ⟨k, hk⟩ := IsNoetherianRing.isNilpotent_nilradical R
  let p : minimalPrimes R → Ideal R := fun i => i
  let f : minimalPrimes R → Ideal R := fun i => p i ^ (k + 1)
  have hcop : Pairwise (Function.onFun IsCoprime f) := fun i j hij =>
    (Ideal.isCoprime_iff_sup_eq.mpr (PIR.sup_eq_top_of_mem_minimalPrimes i.property j.property
      (fun h => hij (Subtype.ext h)))).pow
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
  have : IsPrincipalIdealRing (R ⧸ f i) :=
    IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  refine ugp_of_le_isPrime (P := (p i).map (Ideal.Quotient.mk (f i)))
    (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hker))
    fun Q hQ => ?_
  rw [Ideal.map_le_iff_le_comap]
  have hQ' : (Q.comap (Ideal.Quotient.mk (f i))).IsPrime := Ideal.comap_isPrime _ _
  refine hQ'.le_of_pow_le (n := k + 1) fun x hx => ?_
  have hx0 : Ideal.Quotient.mk (f i) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  simp [hx0]

end T100276

variable {R : Type u} [Ring R]

/-- **T_100276** (Kaplansky): *commutative ∧ principal ideal ring ⟹ UGP (both sides)*.  Only the
left principal ideal hypothesis is used (sides coincide for commutative rings). -/
@[dart_ring_theorem]
theorem T_100276 : P_1 R ∧ P_66.left R → P_157.left R ∧ P_157.right R := by
  rintro ⟨hc, hpir⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  have : IsPrincipalIdealRing R := hpir
  have h : P_157.left R := T100276.ugp_of_isPrincipalIdealRing R
  exact ⟨h, RingProperty.right_of_isMulCommutative hc h⟩

end DartLean
