module

public import DartLean.Slop.RingTheorems.T_101252.ValuationN2DVR
public import DartLean.Slop.CommutativeAlgebra.GoldmanNotDimTwo
public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.Excellence.FiniteJ0ModelsCriteria
public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

/-! # Japanese Goldman domains have open regular locus -/

namespace DartLean

open IsLocalRing

private theorem regular_of_radical_parameter {V : Type*} [CommRing V] [IsDomain V]
    [IsLocalRing V] {t : V} (ht : t ≠ 0) (htm : t ∈ maximalIdeal V)
    (hdiv : ∀ a : V, a ≠ 0 → ∃ n : ℕ, a ∣ t ^ n)
    (hsq : ∀ a : V, t ∣ a ^ 2 → t ∣ a) : IsRegularLocalRing V := by
  classical
  have halg : ∀ a ∈ maximalIdeal V, t ∣ a := by
    intro a ha
    have hne : a ^ 2 + t ≠ 0 := by
      intro h
      have hd : t ∣ a ^ 2 := ⟨-1, by linear_combination h⟩
      obtain ⟨b, hb⟩ := hsq a hd
      have he : t * (t * b ^ 2 + 1) = 0 := by rw [hb] at h; linear_combination h
      have he' := (mul_eq_zero.mp he).resolve_left ht
      have hbad : (1 : V) ∈ maximalIdeal V := by
        have := (maximalIdeal V).sub_mem (show t * b ^ 2 + 1 ∈ maximalIdeal V from
          he' ▸ zero_mem _) (Ideal.mul_mem_right (b ^ 2) _ htm)
        convert this using 1; ring
      exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr hbad)
    have hex : ∃ n : ℕ, (a ^ 2 + t) ∣ t ^ (n + 1) := by
      obtain ⟨n, hn⟩ := hdiv _ hne
      exact ⟨n, hn.trans (pow_dvd_pow t (Nat.le_succ n))⟩
    obtain ⟨c, hc⟩ := Nat.find_spec hex
    have hca : t ∣ c * a := by
      apply hsq
      have h : t ∣ c * a ^ 2 := by
        have hd : t ∣ t ^ (Nat.find hex + 1) := dvd_pow_self t (by omega)
        rw [hc, add_mul] at hd
        have := dvd_sub hd (dvd_mul_right t c)
        rwa [add_sub_cancel_right, mul_comm] at this
      convert h.trans (dvd_mul_left (c * a ^ 2) c) using 1; ring
    obtain ⟨d, hd⟩ := hca
    have he : c + a * d = t ^ Nat.find hex := by
      apply mul_left_cancel₀ ht
      rw [← pow_succ']
      linear_combination -hc - a * hd
    have hn0 : Nat.find hex = 0 := by
      by_contra hn
      have hct : t ∣ c + a * d := he ▸ dvd_pow_self t hn
      have had : t ∣ a * d := by
        apply hsq
        have h : t ∣ a * (c + a * d) - c * a := dvd_sub (hct.trans (dvd_mul_right (c + a * d) a) |>.trans (by rw [mul_comm])) ⟨d, hd⟩
        rw [show a * (c + a * d) - c * a = a * (a * d) by ring] at h
        convert h.trans (dvd_mul_right (a * (a * d)) d) using 1; ring
      obtain ⟨e, he'⟩ := dvd_sub hct had
      rw [add_sub_cancel_right] at he'
      apply Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      refine ⟨e, mul_left_cancel₀ ht ?_⟩
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega, ← pow_succ', hc, he']
      ring
    rw [hn0, pow_zero] at he
    have hcu : IsUnit c := by
      rw [show c = 1 - a * d by linear_combination he]
      exact isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).mp
        (Ideal.mul_mem_right _ _ ha))
    simpa [← mul_assoc] using (hcu.dvd_mul_left.mp (show t ∣ c * a from ⟨d, hd⟩))
  have hm : maximalIdeal V = Ideal.span {t} :=
    le_antisymm (fun a ha => Ideal.mem_span_singleton.mpr (halg a ha))
      ((Ideal.span_singleton_le_iff_mem _).mpr htm)
  have : IsPrincipalIdealRing V := NotJ2.isPrincipalIdealRing_of_maximalIdeal_eq_span hm
    fun a ha => by
      obtain ⟨n, b, hb⟩ := hdiv a ha
      refine ⟨n, fun h => ?_⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      have he : t ^ n * 1 = t ^ n * (t * c * b) := by
        calc
          _ = a * b := by simpa using hb
          _ = _ := by rw [hc, pow_succ]; ring
      have hbad : (1 : V) ∈ maximalIdeal V :=
        mul_left_cancel₀ (pow_ne_zero n ht) he ▸ Ideal.mul_mem_right _ _
          (Ideal.mul_mem_right _ _ htm)
      exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr hbad)
  have : IsDiscreteValuationRing V := ⟨fun h =>
    ht (Ideal.mem_bot.mp (h ▸ htm))⟩
  infer_instance

private theorem japanese_goldman_regularLocus {D : Type*} [CommRing D] [IsDomain D]
    (hN : IsN2 D) {u : D} (hu : u ≠ 0) (hdiv : ∀ a : D, a ≠ 0 → ∃ n : ℕ, a ∣ u ^ n) :
    IsOpen (regularLocus D) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro Q hQ
  suffices h : ∃ s : D, s ∉ Q.asIdeal ∧
      ∀ P : PrimeSpectrum D, s ∉ P.asIdeal → P ∈ regularLocus D by
    obtain ⟨s, hs, hreg⟩ := h
    exact ⟨PrimeSpectrum.basicOpen s, fun P hP => hreg P hP, (PrimeSpectrum.basicOpen s).isOpen, hs⟩
  have hgeneric (P : PrimeSpectrum D) (h : P.asIdeal = ⊥) : P ∈ regularLocus D := by
    have e : P = ⟨⊥, Ideal.isPrime_bot⟩ := PrimeSpectrum.ext h
    rw [e]
    exact FiniteJ0Models.bot_mem_regularLocus D
  have huP (P : PrimeSpectrum D) (hP : P.asIdeal ≠ ⊥) : u ∈ P.asIdeal :=
    mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdiv P.isPrime hP
  by_cases hQ0 : Q.asIdeal = ⊥
  · exact ⟨u, by simpa [hQ0], fun P hP => hgeneric P (by by_contra h; exact hP (huP P h))⟩
  let A := Localization.AtPrime Q.asIdeal
  let j : D →+* A := algebraMap D A
  have hj : Function.Injective j := IsLocalization.injective A Q.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDomain A := IsLocalization.isDomain_localization Q.asIdeal.primeCompl_le_nonZeroDivisors
  have hregA : IsRegularLocalRing A := hQ
  have hdivLoc (P : PrimeSpectrum D) (a : Localization.AtPrime P.asIdeal) (ha : a ≠ 0) :
      ∃ n : ℕ, a ∣ algebraMap D (Localization.AtPrime P.asIdeal) u ^ n := by
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.asIdeal.primeCompl a
    have hb : b ≠ 0 := by
      rintro rfl
      exact ha (IsLocalization.mk'_zero s)
    obtain ⟨n, c, hc⟩ := hdiv b hb
    refine ⟨n, algebraMap D _ c * algebraMap D _ s, ?_⟩
    rw [← map_pow, hc, map_mul, ← IsLocalization.mk'_spec (Localization.AtPrime P.asIdeal) b s]
    ring
  have h145 : P_145 A := P_145_of_forall_dvd_pow (j u) ((map_ne_zero_iff j hj).mpr hu) (hdivLoc Q)
  have hdim : Ring.KrullDimLE 1 A := (Ring.krullDimLE_one_iff_of_noZeroDivisors (R := A)).mpr
    fun p hp hp' => by
      let := hp'
      obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp'.ne_top
      let := hm
      by_cases e : p = m
      · exact e ▸ hm
      · exact False.elim (not_P_145_of_lt_of_lt hp (lt_of_le_of_ne hpm e) h145)
  have hnf : ¬ IsField A := by
    intro hf
    have h := (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
    have hju : j u ∈ maximalIdeal A :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff A Q.asIdeal u).mpr (huP Q hQ0)
    exact (map_ne_zero_iff j hj).mpr hu (by simpa [h] using hju)
  have : IsDiscreteValuationRing A := ((IsDiscreteValuationRing.TFAE A hnf).out 2 1).mp
    (TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one (Ring.krullDimLE_iff.mp hdim))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨⟨t, s⟩, hs⟩ := IsLocalization.mk'_surjective Q.asIdeal.primeCompl π
  change IsLocalization.mk' A t s = π at hs
  have ht : Irreducible (j t) := by
    have e := IsLocalization.mk'_spec A t s
    rw [hs] at e
    rw [← e]
    exact (associated_mul_unit_right π _ (IsLocalization.map_units A s)).irreducible hπ
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff j hj).mpr hu) ht
  obtain ⟨⟨r, s0⟩, hr⟩ := IsLocalization.mk'_surjective Q.asIdeal.primeCompl (↑v⁻¹ : A)
  change IsLocalization.mk' A r s0 = ↑v⁻¹ at hr
  have hspec := IsLocalization.mk'_spec A r s0
  rw [hr] at hspec
  have key : t ^ n * s0 = u * r := hj (by
    simp only [map_mul, map_pow]
    rw [hv, ← hspec]
    linear_combination (-(j t ^ n * j s0)) * v.mul_inv)
  obtain ⟨σ, hσQ, hσ⟩ := PruferJ1.exists_sq_mul_bound_atDVR hN ht
  refine ⟨s0 * σ, fun h => (Q.isPrime.mem_or_mem h).elim s0.property hσQ, fun P hg => ?_⟩
  by_cases hP0 : P.asIdeal = ⊥
  · exact hgeneric P hP0
  have hs0P : (s0 : D) ∉ P.asIdeal := fun h => hg (P.asIdeal.mul_mem_right _ h)
  have hσP : σ ∉ P.asIdeal := fun h => hg (P.asIdeal.mul_mem_left _ h)
  have htP : t ∈ P.asIdeal := P.isPrime.mem_of_pow_mem n <|
    (P.isPrime.mem_or_mem (key ▸ P.asIdeal.mul_mem_right r (huP P hP0))).resolve_right hs0P
  let V := Localization.AtPrime P.asIdeal
  let K := FractionRing D
  let k : D →+* K := algebraMap D K
  let l : D →+* V := algebraMap D V
  have : IsDomain V := IsLocalization.isDomain_localization P.asIdeal.primeCompl_le_nonZeroDivisors
  let f : V →+* K := IsLocalization.lift (g := k) fun s =>
    IsLocalization.map_units (M := nonZeroDivisors D) K
      ⟨s, P.asIdeal.primeCompl_le_nonZeroDivisors s.property⟩
  have hf (a : D) : f (l a) = k a := IsLocalization.lift_eq _ a
  have hfinj : Function.Injective f := by
    let : Algebra V K := f.toAlgebra
    exact (FaithfulSMul.algebraMap_injective V K)
  have ht0 : l t ≠ 0 := fun h => ht.ne_zero (by
    have := (IsFractionRing.injective D K) (by rw [← hf, h, map_zero, map_zero] :
      k t = k 0)
    rw [this, map_zero])
  have hsV : IsUnit (l s0) := IsLocalization.map_units (M := P.asIdeal.primeCompl) V ⟨s0, hs0P⟩
  have huv : l u ∣ l t ^ n := by
    rw [← hsV.dvd_mul_right]
    exact ⟨l r, by simpa only [map_mul, map_pow] using congrArg l key⟩
  refine regular_of_radical_parameter ht0
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff V P.asIdeal t).mpr htP)
    (fun a ha => ?_) ?_
  · obtain ⟨m, hm⟩ := hdivLoc P a ha
    exact ⟨n * m, by rw [pow_mul]; exact hm.trans (pow_dvd_pow_of_dvd huv m)⟩
  · rintro a ⟨b, hb⟩
    let c : K := f a / k t
    have hkt : k t ≠ 0 := by rw [← hf]; exact (map_ne_zero_iff f hfinj).mpr ht0
    have hc : c ^ 2 * k t = f b := by
      have e := congrArg f hb
      rw [map_pow, map_mul, hf] at e
      dsimp [c]
      field_simp
      linear_combination e
    obtain ⟨⟨v', s'⟩, hs'⟩ := IsLocalization.mk'_surjective P.asIdeal.primeCompl b
    change IsLocalization.mk' V v' s' = b at hs'
    have e := congrArg f (IsLocalization.mk'_spec V v' s')
    rw [hs', map_mul, hf, hf, ← hc] at e
    obtain ⟨w, hwP, z, hz⟩ := hσ P.asIdeal P.isPrime hσP c ⟨s', s'.property, v', by rw [← e, mul_comm]⟩
    refine ⟨IsLocalization.mk' V z (⟨w, hwP⟩ : P.asIdeal.primeCompl), hfinj ?_⟩
    have hz' := congrArg f (IsLocalization.mk'_spec V z (⟨w, hwP⟩ : P.asIdeal.primeCompl))
    rw [map_mul, hf, hf, hz, mul_comm (k w)] at hz'
    have hwK : k w ≠ 0 := (map_ne_zero_iff k (IsFractionRing.injective D K)).mpr
      (fun h => hwP (h ▸ P.asIdeal.zero_mem))
    rw [map_mul, hf, mul_right_cancel₀ hwK hz', mul_comm, div_mul_cancel₀ _ hkt]

@[dart_ring_theorem]
theorem T_101871 {R : Type*} [Ring R] : P_138 R ∧ P_145 R → P_141 R := by
  rintro ⟨⟨hc, hdom, hN⟩, hG⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsDomain R := hdom
  obtain ⟨u, hu, hdiv⟩ := exists_forall_dvd_pow_of_P_145 hG
  exact ⟨hc, japanese_goldman_regularLocus (IsN2.of_isJapanese hN) hu hdiv⟩

end DartLean
