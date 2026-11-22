module

public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer

@[expose] public section

/-! # Universal catenarity from a valuation-ring hull (dimension one)

Let `R` be a domain whose only primes are `0` and a maximal ideal `𝔪`, and suppose there is a
valuation ring `V` with `R ⊆ V ⊆ K = Frac R`, integral over `R`, such that `V = R + 𝔪V` and
`𝔪V ≠ V`.  Then `R` is universally catenary.  (This is the case of A. Bouvier, D. E. Dobbs,
M. Fontana, *Universally catenarian integral domains*, Adv. Math. 72 (1988), Cor. 6.3, needed
for Grams' ring `R_60`: a one-dimensional local domain whose integral closure is a valuation ring
with the same residue field.)

* `relTrdeg_le_of_valuationHull` — the **dimension inequality** `trdeg κ(Q) ≤ trdeg κ(P)` for
  primes `P ⊆ Q` of a finite-type `R`-algebra `A` with `P ∩ R = 0`, `Q ∩ R = 𝔪`.  Given a relation
  `G(z) ∈ P` with `G ≠ 0`, divide `G` by a coefficient of least value in `V`, pass to the ring
  `D' = (A/P)[V]` inside `Frac(A/P)` (integral over `A/P`), take a prime `𝔮'` of `D'` over `Q/P`,
  and reduce the normalized relation modulo `𝔮'`: by `V = R + 𝔪V` its coefficients come from `R`,
  one of them a unit, giving a relation `H(z) ∈ Q` with a coefficient outside `𝔪`.
* `isCatenaryOrder_of_two_primes` — the grading argument of
  `UCPrufer.isCatenaryOrder_of_locallyChain` with height `0`/`1`, assuming the dimension
  inequality across `0 ⊂ 𝔪`.
* `isUniversallyCatenaryRing_of_valuationHull` — the assembly.
-/

namespace DartLean

namespace UCHull

open UCPrufer

/-- In a valuation ring, a finite nonempty family has a member dividing all the others. -/
theorem exists_dvd_all {V ι : Type*} [CommRing V] [IsDomain V] [ValuationRing V] (f : ι → V)
    (T : Finset ι) (hT : T.Nonempty) : ∃ i ∈ T, ∀ j ∈ T, f i ∣ f j := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT (by simp)
  | insert a T ha ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, by simp, fun j hj => ?_⟩
      obtain rfl : j = a := by simpa using hj
      exact dvd_rfl
    · obtain ⟨i, hi, hmin⟩ := ih hne
      obtain ⟨c, h | h⟩ := ValuationRing.cond (f i) (f a)
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨c, h.symm⟩
        · exact hmin j hj
      · refine ⟨a, Finset.mem_insert_self _ _, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact dvd_rfl
        · exact (Dvd.intro c h).trans (hmin j hj)

section DI

variable {R V K A : Type*} [CommRing R] [CommRing V] [IsDomain V] [ValuationRing V]
  [Field K] [Algebra R V] [Algebra V K] [Algebra R K] [IsScalarTower R V K] [IsFractionRing R K]
  [CommRing A] [Algebra R A]

/-- **Dimension inequality across `0 ⊂ 𝔪` from a valuation-ring hull.** -/
theorem relTrdeg_le_of_valuationHull [Algebra.FiniteType R A] [Algebra.IsIntegral R V]
    (hinj : Function.Injective (algebraMap V K)) (m : Ideal R)
    (hlift : ∀ v : V, ∃ r : R, v - algebraMap R V r ∈ m.map (algebraMap R V))
    (hone : (1 : V) ∉ m.map (algebraMap R V))
    {P Q : Ideal A} [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P ≤ Q)
    (hP0 : P.comap (algebraMap R A) = ⊥) (hQm : Q.comap (algebraMap R A) = m) :
    relTrdeg R Q ≤ relTrdeg R P := by
  classical
  obtain ⟨z, hind, -⟩ := exists_lift_basis (R := R) Q
  refine card_le_relTrdeg P ((algebraicIndependent_mk_iff P z).mpr fun G hG m₀ => ?_)
  rw [hP0, Ideal.mem_bot]
  by_contra hm₀
  have hRV : Function.Injective (algebraMap R V) := by
    have h := IsFractionRing.injective R K
    rw [IsScalarTower.algebraMap_eq R V K, RingHom.coe_comp] at h
    exact h.of_comp
  -- Step 1: normalize `G` in `V`.
  set a : (Fin (relTrdeg R Q) →₀ ℕ) → V := fun n => algebraMap R V (G.coeff n) with ha
  obtain ⟨i₀, hi₀, hdvd⟩ :=
    exists_dvd_all a G.support ⟨m₀, MvPolynomial.mem_support_iff.mpr hm₀⟩
  choose! c hc using hdvd
  have ha₀ : a i₀ ≠ 0 := fun h =>
    (MvPolynomial.mem_support_iff.mp hi₀) (hRV (by rw [map_zero]; exact h))
  have hc₀ : c i₀ = 1 := by
    have := hc i₀ hi₀
    exact (mul_right_eq_self₀.mp this.symm).resolve_right ha₀
  -- Step 2: the field `F = Frac (A ⧸ P)` and the map `V → F`.
  let D := A ⧸ P
  let F := FractionRing D
  let πA : A →+* F := (algebraMap D F).comp (Ideal.Quotient.mk P)
  let ρ : R →+* F := πA.comp (algebraMap R A)
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have h1 : Ideal.Quotient.mk P (algebraMap R A r) = 0 :=
      (IsFractionRing.injective D F) (by rw [map_zero]; exact hr)
    have h2 : r ∈ P.comap (algebraMap R A) := Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    rwa [hP0, Ideal.mem_bot] at h2
  let φK : K →+* F := IsFractionRing.lift hρ
  let φV : V →+* F := φK.comp (algebraMap V K)
  have hφVR : ∀ r : R, φV (algebraMap R V r) = ρ r := by
    intro r
    simp only [φV, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact IsFractionRing.lift_algebraMap hρ r
  have hφVinj : Function.Injective φV := φK.injective.comp hinj
  -- the relation in `F`
  let w : (Fin (relTrdeg R Q) →₀ ℕ) → F := fun n => ∏ i ∈ n.support, πA (z i) ^ n i
  have hrelF : ∑ n ∈ G.support, φV (c n) * w n = 0 := by
    have h0 : πA (MvPolynomial.aeval z G) = 0 := by
      simp only [πA, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
    rw [MvPolynomial.map_aeval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq] at h0
    have h1 : ∀ n ∈ G.support, (πA.comp (algebraMap R A)) (G.coeff n) * ∏ i ∈ n.support,
        πA (z i) ^ n i = φV (a i₀) * (φV (c n) * w n) := by
      intro n hn
      change ρ (G.coeff n) * _ = _
      rw [← hφVR, ← mul_assoc, ← map_mul, ← hc n hn]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (fun h => ha₀ (hφVinj (by rw [h, map_zero])))
  -- Step 3: `D' = D[V] ⊆ F` is integral over `D`; a prime of `D'` over `Q ⧸ P`.
  let D' : Subalgebra D F := Algebra.adjoin D (Set.range φV)
  have hint : ∀ v : V, IsIntegral D (φV v) := by
    intro v
    refine IsIntegral.map_of_comp_eq ((Ideal.Quotient.mk P).comp (algebraMap R A)) φV ?_
      (Algebra.IsIntegral.isIntegral (R := R) v)
    ext r
    simp only [RingHom.comp_apply]
    rw [hφVR]
    rfl
  have hD'int : Algebra.IsIntegral D D' := by
    refine ⟨fun y => ?_⟩
    have hle : D' ≤ integralClosure D F :=
      Algebra.adjoin_le fun y hy => by
        obtain ⟨v, rfl⟩ := hy
        exact hint v
    exact (isIntegral_algHom_iff D'.val Subtype.val_injective).mp (hle y.property)
  let 𝔮 : Ideal D := Q.map (Ideal.Quotient.mk P)
  have h𝔮 : 𝔮.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPQ)
  have hmem𝔮 : ∀ x : A, Ideal.Quotient.mk P x ∈ 𝔮 ↔ x ∈ Q := fun x => Ideal.mem_quotient_iff_mem hPQ
  obtain ⟨𝔮', -, h𝔮', h𝔮'u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔮 (⊥ : Ideal D') (by
    intro x hx
    have h1 : algebraMap D D' x = 0 := hx
    have h2 : algebraMap D F x = 0 := by
      have := congrArg Subtype.val h1
      simpa using this
    rw [(IsFractionRing.injective D F) (h2.trans (map_zero _).symm)]
    exact 𝔮.zero_mem)
  -- Step 4: reduce modulo `𝔮'`.
  let ψ : V →+* D' := φV.codRestrict D' fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let θ : A →+* D' := (algebraMap D D').comp (Ideal.Quotient.mk P)
  have hθ : ∀ x : A, (θ x : F) = πA x := fun x => rfl
  have hψR : ∀ r : R, ψ (algebraMap R V r) = θ (algebraMap R A r) := by
    intro r
    apply Subtype.ext
    change φV (algebraMap R V r) = πA (algebraMap R A r)
    rw [hφVR]
    rfl
  have hmV : ∀ x ∈ m.map (algebraMap R V), ψ x ∈ 𝔮' := by
    intro x hx
    have hle : m.map (algebraMap R V) ≤ 𝔮'.comap ψ := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change ψ (algebraMap R V r) ∈ 𝔮'
      rw [hψR]
      have h1 : Ideal.Quotient.mk P (algebraMap R A r) ∈ 𝔮 :=
        (hmem𝔮 _).mpr (by rw [← hQm] at hr; exact hr)
      rw [← h𝔮'u] at h1
      exact h1
    exact hle hx
  choose r hr using hlift
  set H : MvPolynomial (Fin (relTrdeg R Q)) R :=
    ∑ n ∈ G.support, MvPolynomial.monomial n (r (c n)) with hH
  have hθH : θ (MvPolynomial.aeval z H) ∈ 𝔮' := by
    have hzero : ∑ n ∈ G.support, ψ (c n) * ∏ i ∈ n.support, θ (z i) ^ n i = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
        SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero]
      exact hrelF
    have hexp : θ (MvPolynomial.aeval z H) =
        ∑ n ∈ G.support, θ (algebraMap R A (r (c n))) * ∏ i ∈ n.support, θ (z i) ^ n i := by
      rw [hH, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
      simp only [map_pow]
    rw [hexp, ← sub_zero (∑ n ∈ G.support, _), ← hzero, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun n _ => ?_
    rw [← sub_mul, ← hψR]
    refine Ideal.mul_mem_right _ _ ?_
    have := hmV _ (hr (c n))
    rw [map_sub] at this
    rw [← neg_sub, neg_mem_iff]
    exact this
  have hHQ : MvPolynomial.aeval z H ∈ Q := by
    rw [← hmem𝔮, ← h𝔮'u]
    exact hθH
  -- Step 5: the coefficient at `i₀` is `r 1 ∈ 𝔪`, so `1 ∈ 𝔪V`.
  have hcoef := (algebraicIndependent_mk_iff Q z).mp hind H hHQ i₀
  have hHi₀ : H.coeff i₀ = r (c i₀) := by
    rw [hH, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hi₀, ↓reduceIte]
  rw [hHi₀, hc₀, hQm] at hcoef
  apply hone
  have h1 := hr 1
  have h2 : algebraMap R V (r 1) ∈ m.map (algebraMap R V) := Ideal.mem_map_of_mem _ hcoef
  simpa using (m.map (algebraMap R V)).add_mem h1 h2

end DI

section Catenary

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Catenarity over a ring with two primes.** If the primes of `R` are `⊥` and `m`, and the
dimension inequality holds across `⊥ ⊂ m` in `A`, then every finite-type `R`-algebra `A` is
catenary. -/
theorem isCatenaryOrder_of_two_primes [Algebra.FiniteType R A] (m : Ideal R)
    (hprime : ∀ p : Ideal R, p.IsPrime → p = ⊥ ∨ p = m)
    (hDI : ∀ P Q : Ideal A, P.IsPrime → Q.IsPrime → P ≤ Q →
      P.comap (algebraMap R A) = ⊥ → Q.comap (algebraMap R A) = m → relTrdeg R Q ≤ relTrdeg R P) :
    IsCatenaryOrder (PrimeSpectrum A) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := R) (A := A)
  set f := algebraMap R A
  let H : PrimeSpectrum A → ℕ := fun P => if P.asIdeal.comap f = ⊥ then 0 else 1
  let g : PrimeSpectrum A → ℕ := fun P => H P + (t.card - relTrdeg R P.asIdeal)
  have hbound : ∀ P : PrimeSpectrum A, relTrdeg R P.asIdeal ≤ t.card :=
    fun P => relTrdeg_le_card P.asIdeal t ht
  -- strictly growing contraction: `⊥ ⊂ m`
  have hstep : ∀ P Q : PrimeSpectrum A, P.asIdeal.comap f < Q.asIdeal.comap f →
      P.asIdeal.comap f = ⊥ ∧ Q.asIdeal.comap f = m ∧ H P = 0 ∧ H Q = 1 := by
    intro P Q h
    have hPb : P.asIdeal.comap f = ⊥ := by
      rcases hprime _ (Ideal.comap_isPrime f P.asIdeal) with h1 | h1
      · exact h1
      · rcases hprime _ (Ideal.comap_isPrime f Q.asIdeal) with h2 | h2
        · exact absurd (h2 ▸ h) (by simp)
        · exact absurd (h1 ▸ h2 ▸ h) (lt_irrefl _)
    have hQm : Q.asIdeal.comap f = m := by
      rcases hprime _ (Ideal.comap_isPrime f Q.asIdeal) with h2 | h2
      · exact absurd (hPb ▸ h2 ▸ h) (lt_irrefl _)
      · exact h2
    have hQb : Q.asIdeal.comap f ≠ ⊥ := fun h' => (hPb ▸ h' ▸ h).ne rfl
    exact ⟨hPb, hQm, by simp [H, hPb], by simp [H, hQb]⟩
  have hcmono : ∀ P Q : PrimeSpectrum A, P ≤ Q → P.asIdeal.comap f ≤ Q.asIdeal.comap f :=
    fun P Q h => Ideal.comap_mono (f := f) h
  have hcov : ∀ P Q : PrimeSpectrum A, P ⋖ Q → g Q = g P + 1 := by
    intro P Q hPQ
    have hle : P.asIdeal ≤ Q.asIdeal := hPQ.1.le
    have hbetw : ∀ Q' : Ideal A, Q'.IsPrime → P.asIdeal ≤ Q' → Q' ≤ Q.asIdeal →
        Q' ≠ P.asIdeal → Q' = Q.asIdeal := by
      intro Q' hQ' h1 h2 h3
      by_contra h4
      exact hPQ.2 (c := ⟨Q', hQ'⟩)
        (lt_of_le_of_ne h1 fun h => h3 (congrArg PrimeSpectrum.asIdeal h).symm)
        (lt_of_le_of_ne h2 fun h => h4 (congrArg PrimeSpectrum.asIdeal h))
    rcases (hcmono P Q hPQ.1.le).eq_or_lt with heq | hlt
    · have hH : H Q = H P := by simp only [H, heq]
      have h1 := relTrdeg_lt_of_lt_of_comap_eq (R := R) (P := P.asIdeal) (Q := Q.asIdeal) hPQ.1
        heq.symm
      obtain ⟨x, hxQ, hxP⟩ := IsConcreteLE.exists_of_lt (show P.asIdeal < Q.asIdeal from hPQ.1)
      have h2 := relTrdeg_le_add_of_minimal (R := R) hle {x} (by simpa using hxQ)
        fun Q' hQ' h1 h2 _ h4 => hbetw Q' hQ' h1 h2 fun h => hxP (h ▸ h4 (by simp))
      have := hbound P
      have := hbound Q
      simp only [g, hH, Finset.card_singleton] at h2 ⊢
      omega
    · obtain ⟨hPb, hQm, hHP, hHQ⟩ := hstep P Q hlt
      have h1 := hDI P.asIdeal Q.asIdeal inferInstance inferInstance hle hPb hQm
      have h2 := relTrdeg_le_add_of_minimal (R := R) hle ∅ (by simp)
        fun Q' hQ' h1 h2 h3 _ => by
          refine hbetw Q' hQ' h1 h2 ?_
          rintro rfl
          apply hlt.ne
          refine le_antisymm (Ideal.comap_mono hle) fun r hr => ?_
          exact h3 r hr
      have := hbound P
      have := hbound Q
      simp only [g, hHP, hHQ, Finset.card_empty, add_zero] at h2 ⊢
      omega
  refine isCatenaryOrder_of_grade g ?_ hcov
  intro P Q hPQ
  have hle : P.asIdeal ≤ Q.asIdeal := hPQ.le
  rcases (hcmono P Q hPQ.le).eq_or_lt with heq | hlt
  · have hH : H Q = H P := by simp only [H, heq]
    have h1 := relTrdeg_lt_of_lt_of_comap_eq (R := R) (P := P.asIdeal) (Q := Q.asIdeal) hPQ
      heq.symm
    have := hbound P
    simp only [g, hH]
    omega
  · obtain ⟨hPb, hQm, hHP, hHQ⟩ := hstep P Q hlt
    have h2 := hDI P.asIdeal Q.asIdeal inferInstance inferInstance hle hPb hQm
    have := hbound P
    simp only [g, hHP, hHQ]
    omega

end Catenary

/-- **Universal catenarity from a valuation-ring hull.** Let `R` be a domain whose primes are `⊥`
and `m`, and `V` a valuation ring with `R ⊆ V ⊆ K = Frac R` (`V → K` injective), integral over
`R`, with `V = R + mV` and `mV ≠ V`.  Then `R` is universally catenary. -/
theorem isUniversallyCatenaryRing_of_valuationHull {R : Type*} (V K : Type*) [CommRing R]
    [IsDomain R] [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra R V]
    [Algebra V K] [Algebra R K] [IsScalarTower R V K] [IsFractionRing R K]
    [Algebra.IsIntegral R V] (hinj : Function.Injective (algebraMap V K)) (m : Ideal R)
    (hprime : ∀ p : Ideal R, p.IsPrime → p = ⊥ ∨ p = m)
    (hlift : ∀ v : V, ∃ r : R, v - algebraMap R V r ∈ m.map (algebraMap R V))
    (hone : (1 : V) ∉ m.map (algebraMap R V)) :
    IsUniversallyCatenaryRing R := by
  intro A _ _ _
  exact isCatenaryOrder_of_two_primes m hprime fun P Q hP hQ hPQ hP0 hQm =>
    relTrdeg_le_of_valuationHull (K := K) hinj m hlift hone hPQ hP0 hQm

end UCHull

end DartLean
