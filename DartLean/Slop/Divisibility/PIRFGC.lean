module

public import Mathlib.RingTheory.Finiteness.Nakayama

public import DartLean.Slop.RingTheorems.T_503
public import DartLean.Slop.Rings.R_10.ArtinianChainWitness
public import DartLean.Slop.Completion.AdicCompletionFGC
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.Noetherian.Nilpotent

@[expose] public section

universe u

namespace DartLean

/-! # A commutative principal ideal ring is FGC

The classical structure theorem for commutative principal ideal rings (Zariski–Samuel, *Commutative
Algebra* I, Ch. IV §15, Theorem 33) writes such a ring as a finite product of principal ideal
domains and Artinian local principal ideal rings.  We prove the part of it that FGC needs, and then
FGC itself (C. Faith, *Rings and Things*, 5.1B "Classical PIR theorem"):

* `PIR.exists_smul_eq_zero_of_lt_maximal`: if `P ⊊ m` with `P` prime and `m` maximal then
  `P = m P` (as `m = (t)` and `t ∉ P`), so by Nakayama some `s ∉ m` kills `P`;
* hence a non-maximal prime lies in every prime of the same maximal ideal, so distinct minimal
  primes are comaximal (`PIR.sup_eq_top_of_mem_minimalPrimes`);
* with `nil(R)^k = 0`, the Chinese remainder theorem gives `R ≅ ∏ R ⧸ pᵢ^k` over the minimal primes;
* a PIR `A` with a prime `P` contained in every prime is either a domain (if `P` is not maximal,
  the annihilator of `P` lies in no maximal ideal) — a PID, FGC by `T_507` + `T_503` — or has `P` as
  its only prime, hence is an Artinian local PIR, whose elements are `tᵏ·unit` for `m = (t)`, so it
  is a chain ring and FGC by Kaplansky (`T_505`).
-/

namespace PIR

variable {R : Type u} [CommRing R] [IsPrincipalIdealRing R]

/-- **`P ⊊ m` ⟹ `P = m P` ⟹ some `s ∉ m` kills `P`.** -/
theorem exists_smul_eq_zero_of_lt_maximal {P m : Ideal R} (hP : P.IsPrime) (hm : m.IsMaximal)
    (hPm : P ≤ m) (hne : P ≠ m) : ∃ s ∉ m, ∀ x ∈ P, s * x = 0 := by
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal m).principal
  have htP : t ∉ P := fun h => hne (le_antisymm hPm (by
    rw [ht, Ideal.submodule_span_eq, Ideal.span_le, Set.singleton_subset_iff]
    exact h))
  have hle : P ≤ m • P := by
    intro x hx
    have hxm : x ∈ Submodule.span R {t} := ht ▸ hPm hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hxm
    have hy : y ∈ P := (hP.mem_or_mem hx).resolve_right htP
    rw [mul_comm]
    exact Submodule.smul_mem_smul (ht ▸ Submodule.mem_span_singleton_self t) hy
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul m P
    (IsNoetherian.noetherian P) hle
  refine ⟨1 - r, fun h => hm.ne_top ((Ideal.eq_top_iff_one _).mpr ?_), fun x hx => ?_⟩
  · simpa using m.add_mem hr h
  · have := hr' x hx
    rw [smul_eq_mul] at this
    rw [sub_mul, one_mul, this, sub_self]

/-- A non-maximal prime `P ≤ m` lies in every prime `Q ≤ m`. -/
theorem le_of_lt_maximal {P m Q : Ideal R} (hP : P.IsPrime) (hm : m.IsMaximal)
    (hPm : P ≤ m) (hne : P ≠ m) (hQ : Q.IsPrime) (hQm : Q ≤ m) : P ≤ Q := by
  obtain ⟨s, hs, hsP⟩ := exists_smul_eq_zero_of_lt_maximal hP hm hPm hne
  intro x hx
  have : s * x ∈ Q := (hsP x hx).symm ▸ Q.zero_mem
  exact (hQ.mem_or_mem this).resolve_left fun h => hs (hQm h)

/-- **Distinct minimal primes of a commutative PIR are comaximal.** -/
theorem sup_eq_top_of_mem_minimalPrimes {p q : Ideal R} (hp : p ∈ minimalPrimes R)
    (hq : q ∈ minimalPrimes R) (hpq : p ≠ q) : p ⊔ q = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  have hpm : p ≤ m := le_sup_left.trans hle
  have hqm : q ≤ m := le_sup_right.trans hle
  by_cases hpm' : p = m
  · exact hpq (le_antisymm (hp.2 ⟨hq.1.1, bot_le⟩ (hpm' ▸ hqm)) (hpm' ▸ hqm))
  · have h1 : p ≤ q := le_of_lt_maximal hp.1.1 hm hpm hpm' hq.1.1 hqm
    exact hpq (le_antisymm h1 (hq.2 ⟨hp.1.1, bot_le⟩ h1))

/-- **An Artinian local principal ideal ring is a chain ring**: with `m = (t)` and `t` nilpotent,
every element is `tᵏ · unit`. -/
theorem preValuationRing_of_isArtinianRing {A : Type u} [CommRing A] [IsPrincipalIdealRing A]
    [IsLocalRing A] [IsArtinianRing A] : PreValuationRing A := by
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal A)).principal
  have htm : t ∈ IsLocalRing.maximalIdeal A := ht ▸ Submodule.mem_span_singleton_self t
  obtain ⟨n, hn⟩ : IsNilpotent t := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson (R := A)
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hn
    refine ⟨n, ?_⟩
    have : t ^ n ∈ IsLocalRing.maximalIdeal A ^ n := Ideal.pow_mem_pow htm n
    rw [hn] at this
    simpa using this
  have key : ∀ N : ℕ, ∀ a : A, (∃ k u, IsUnit u ∧ a = t ^ k * u) ∨ ∃ b, a = t ^ N * b := by
    intro N
    induction N with
    | zero => exact fun a => Or.inr ⟨a, by simp⟩
    | succ N ih =>
      intro a
      rcases ih a with h | ⟨b, rfl⟩
      · exact Or.inl h
      · by_cases hb : IsUnit b
        · exact Or.inl ⟨N, b, hb, rfl⟩
        · have hbm : b ∈ Submodule.span A {t} := ht ▸ (IsLocalRing.mem_maximalIdeal b).mpr hb
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hbm
          exact Or.inr ⟨c, by rw [smul_eq_mul]; ring⟩
  have hform : ∀ a : A, ∃ k u, IsUnit u ∧ a = t ^ k * u := fun a => by
    rcases key n a with h | ⟨b, hb⟩
    · exact h
    · exact ⟨n, 1, isUnit_one, by rw [hb, hn]; simp⟩
  have hdvd : ∀ k l : ℕ, k ≤ l → ∀ u v : A, IsUnit u → t ^ k * u ∣ t ^ l * v := by
    intro k l hkl u v hu
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    refine ⟨t ^ d * v * ↑hu.unit⁻¹, ?_⟩
    rw [pow_add]
    linear_combination (-(t ^ k * t ^ d * v)) * hu.mul_val_inv
  refine PreValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
  obtain ⟨k, u, hu, rfl⟩ := hform a
  obtain ⟨l, v, hv, rfl⟩ := hform b
  rcases le_total k l with hkl | hlk
  · exact Or.inl (hdvd k l hkl u v hu)
  · exact Or.inr (hdvd l k hlk v u hv)

/-- **A principal ideal domain is FGC** (`T_507` + `T_503`). -/
theorem isFGCRing_of_isDomain {A : Type u} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] :
    IsFGCRing A := by
  have h169 : P_169 A := T_507_of_ringKrullDim_le_one inferInstance inferInstance
    (Ring.krullDimLE_iff.mp (IsPrincipalIdealRing.krullDimLE_one A))
  obtain ⟨_, h⟩ := T_503 ⟨h169, Or.inl ⟨inferInstance, inferInstance⟩⟩
  exact h

/-- **A principal ideal ring with a prime contained in every prime is FGC**: it is a domain or an
Artinian local chain ring. -/
theorem isFGCRing_of_le_isPrime {A : Type u} [CommRing A] [IsPrincipalIdealRing A] {P : Ideal A}
    (hP : P.IsPrime) (hle : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) : IsFGCRing A := by
  by_cases hmax : P.IsMaximal
  · have huniq : ∀ Q : Ideal A, Q.IsPrime → Q = P := fun Q hQ =>
      (hmax.eq_of_le hQ.ne_top (hle Q hQ)).symm
    have : IsLocalRing A :=
      IsLocalRing.of_unique_max_ideal ⟨P, hmax, fun Q hQ => huniq Q hQ.isPrime⟩
    have : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ fun Q hQ => huniq Q hQ ▸ hmax
    have : IsArtinianRing A := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have : PreValuationRing A := preValuationRing_of_isArtinianRing
    exact Kaplansky.isFGCRing_of_isAlmostMaximalValuation
      (isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing A)
  · have hann : Submodule.annihilator P = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle'⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨s, hs, hsP⟩ := exists_smul_eq_zero_of_lt_maximal hP hm (hle m hm.isPrime)
        (fun h => hmax (h ▸ hm))
      exact hs (hle' (Submodule.mem_annihilator.mpr fun x hx => hsP x hx))
    have hbot : P = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have h1 : (1 : A) ∈ Submodule.annihilator P := hann ▸ Submodule.mem_top
      simpa using Submodule.mem_annihilator.mp h1 x hx
    have : (⊥ : Ideal A).IsPrime := hbot ▸ hP
    have : IsDomain A := IsDomain.of_bot_isPrime A
    exact isFGCRing_of_isDomain

end PIR

open PIR in
/-- **A commutative principal ideal ring is FGC** (Faith, *Rings and Things*, 5.1B). -/
theorem isFGCRing_of_isPrincipalIdealRing (R : Type u) [CommRing R] [IsPrincipalIdealRing R] :
    IsFGCRing R := by
  classical
  have : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  obtain ⟨k, hk⟩ := IsNoetherianRing.isNilpotent_nilradical R
  let p : minimalPrimes R → Ideal R := fun i => i
  let f : minimalPrimes R → Ideal R := fun i => p i ^ (k + 1)
  have hcop : Pairwise (Function.onFun IsCoprime f) := fun i j hij =>
    (Ideal.isCoprime_iff_sup_eq.mpr (sup_eq_top_of_mem_minimalPrimes i.property j.property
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
  refine AdicFGC.isFGCRing_of_ringEquiv e.symm (motive_pi (motive := fun A _ => IsFGCRing A)
    (fun A _ _ => AdicFGC.isFGCRing_of_subsingleton isFGCRing_z4Witness)
    (fun A B _ _ hA hB => IsFGCRing.prod hA hB)
    (fun A B _ _ e h => AdicFGC.isFGCRing_of_ringEquiv e h) _ _ fun i => ?_)
  have hpi : (p i).IsPrime := i.property.1.1
  have hker : f i ≤ p i := Ideal.pow_le_self (Nat.succ_ne_zero k)
  have : IsPrincipalIdealRing (R ⧸ f i) :=
    IsPrincipalIdealRing.of_surjective _ Ideal.Quotient.mk_surjective
  refine isFGCRing_of_le_isPrime (P := (p i).map (Ideal.Quotient.mk (f i)))
    (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hker))
    fun Q hQ => ?_
  rw [Ideal.map_le_iff_le_comap]
  have hQ' : (Q.comap (Ideal.Quotient.mk (f i))).IsPrime := Ideal.comap_isPrime _ _
  refine hQ'.le_of_pow_le (n := k + 1) fun x hx => ?_
  have hx0 : Ideal.Quotient.mk (f i) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  simp [hx0]

end DartLean
