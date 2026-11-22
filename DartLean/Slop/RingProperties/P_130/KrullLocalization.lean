module

public import DartLean.Slop.RingProperties.P_130.Def

@[expose] public section

universe u

namespace DartLean

namespace KrullLoc

/-! ### Heights are preserved by the prime correspondence of a localization -/

/-- Contraction along the localization map `R → M⁻¹R`, as an order embedding of prime spectra.
This is `IsLocalization.orderEmbedding` transported to `PrimeSpectrum`; unlike
`IsLocalization.primeSpectrumOrderIso` it lands in the *ambient* `PrimeSpectrum R`, which is what
`Order.height` computations need. -/
def specComap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (M : Submonoid R)
    [IsLocalization M A] : PrimeSpectrum A ↪o PrimeSpectrum R where
  toFun q := ⟨q.asIdeal.comap (algebraMap R A), q.isPrime.comap _⟩
  inj' p q h := PrimeSpectrum.ext
    ((IsLocalization.orderEmbedding M A).injective (congrArg PrimeSpectrum.asIdeal h))
  map_rel_iff' {p q} := by
    simp only [← PrimeSpectrum.asIdeal_le_asIdeal]
    exact (IsLocalization.orderEmbedding M A).le_iff_le

@[simp]
theorem specComap_asIdeal {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (M : Submonoid R)
    [IsLocalization M A] (q : PrimeSpectrum A) :
    (specComap M (A := A) q).asIdeal = q.asIdeal.comap (algebraMap R A) := rfl

/-- **Contraction along a localization map preserves the height of a prime.**

The primes of `A = M⁻¹R` correspond to the primes of `R` disjoint from `M`
(`IsLocalization.orderIsoOfPrime`), and that subset of `Spec R` is *downward closed*, so every
chain below `Q.under R` already comes from a chain below `Q`.  `Order.height_eq_of_strictMono`
packages exactly this. -/
theorem height_comap_of_isLocalization {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (Q : Ideal A) [hQ : Q.IsPrime] :
    (Q.comap (algebraMap R A)).height = Q.height := by
  classical
  have hdown : ∀ (a : PrimeSpectrum A) (b : PrimeSpectrum R), b < specComap (A := A) M a →
      ∃ a' : PrimeSpectrum A, a' < a ∧ specComap (A := A) M a' = b := by
    intro a b hba
    have hdisj : Disjoint (M : Set R) (b.asIdeal : Set R) := by
      refine Set.disjoint_of_subset_right ?_
        ((IsLocalization.isPrime_iff_isPrime_disjoint M A a.asIdeal).mp a.isPrime).2
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hba.le
    have hp : (b.asIdeal.map (algebraMap R A)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M A _ b.isPrime hdisj
    have hfb : specComap (A := A) M ⟨b.asIdeal.map (algebraMap R A), hp⟩ = b :=
      PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint M A b.isPrime hdisj)
    exact ⟨⟨b.asIdeal.map (algebraMap R A), hp⟩,
      (specComap (A := A) M).lt_iff_lt.mp (by rw [hfb]; exact hba), hfb⟩
  have key := Order.height_eq_of_strictMono _ (specComap (A := A) M).strictMono hdown ⟨Q, hQ⟩
  have h1 : Q.height = Order.height (⟨Q, hQ⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩
  have h2 : (Q.comap (algebraMap R A)).height =
      Order.height (specComap (A := A) M ⟨Q, hQ⟩) :=
    PrimeSpectrum.height_eq_orderHeight (specComap (A := A) M ⟨Q, hQ⟩)
  rw [h1, h2, key]

/-! ### Discrete valuation rings: a nonzero element divides a power of any non-unit -/

/-- **In a DVR every nonzero element divides a power of every non-unit.**  If `b = u·ϖⁿ` and
`t` is a non-unit then `ϖ ∣ t`, so `b ∣ ϖⁿ ∣ tⁿ`.  This is the valuation inequality
`v(b) ≤ n·v(t)` in divisibility form, and it is all the valuation theory the Krull-domain
localization argument needs. -/
theorem exists_dvd_pow_of_not_isUnit {D : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] {b : D} (hb : b ≠ 0) {t : D} (ht : ¬ IsUnit t) :
    ∃ n : ℕ, b ∣ t ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hϖ
  have hϖt : ϖ ∣ t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · exact dvd_zero ϖ
    · obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 hϖ
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd (by simp) ht
      · exact Dvd.dvd.mul_left (dvd_pow_self ϖ hm.ne') _
  refine ⟨n, dvd_trans ⟨(u⁻¹ : Dˣ), ?_⟩ (pow_dvd_pow_of_dvd hϖt n)⟩
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- **Clearing denominators at a height-one prime.**  If `R_P` is a DVR, `b ≠ 0` and `t ∈ P`,
then some power of `t` is a multiple of `b` inside `R_P`; written back in `R` (using that
`R → R_P` is injective) this says `tⁿ · d = b · c` for some `d ∉ P`. -/
theorem exists_pow_mul_eq_of_mem {R : Type u} [CommRing R] [IsDomain R] {P : Ideal R}
    [hP : P.IsPrime] (hdvr : IsDiscreteValuationRing (Localization.AtPrime P))
    {b : R} (hb : b ≠ 0) {t : R} (ht : t ∈ P) :
    ∃ (n : ℕ) (c d : R), d ∉ P ∧ t ^ n * d = b * c := by
  set D := Localization.AtPrime P
  set g := algebraMap R D
  have hinj : Function.Injective g :=
    IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  have hgb : g b ≠ 0 := fun h => hb (hinj (by simpa using h))
  have hgt : ¬ IsUnit (g t) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff D P t]
    exact fun h => h ht
  obtain ⟨n, z, hz⟩ := exists_dvd_pow_of_not_isUnit hgb hgt
  obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq (S := D) P.primeCompl z
  refine ⟨n, c, (d : R), d.property, hinj ?_⟩
  have hspec : IsLocalization.mk' D c d * g (d : R) = g c := IsLocalization.mk'_spec D c d
  calc g (t ^ n * (d : R)) = g t ^ n * g (d : R) := by rw [map_mul, map_pow]
    _ = g b * (IsLocalization.mk' D c d * g (d : R)) := by rw [hz]; ring
    _ = g b * g c := by rw [hspec]
    _ = g (b * c) := by rw [map_mul]

/-! ### Clause 2 of `IsKrullDomainPred`, in an arbitrary field of fractions -/

/-- "`x` lies in the subring `R_P` of `K`", spelled exactly the way `IsKrullDomainPred`'s second
clause spells it (as a fraction with denominator outside `P`). -/
def MemAt {R : Type u} [CommRing R] {K : Type u} [CommRing K] [Algebra R K] (P : Ideal R)
    (x : K) : Prop :=
  ∃ a s : R, s ∉ P ∧ x * algebraMap R K s = algebraMap R K a

theorem memAt_algebraMap {R : Type u} [CommRing R] {K : Type u} [CommRing K] [Algebra R K]
    {P : Ideal R} (hP : P.IsPrime) (r : R) : MemAt P (algebraMap R K r) :=
  ⟨r, 1, fun h => hP.ne_top (Ideal.eq_top_iff_one P |>.mpr h), by simp⟩

theorem MemAt.mul {R : Type u} [CommRing R] {K : Type u} [CommRing K] [Algebra R K]
    {P : Ideal R} (hP : P.IsPrime) {x y : K} (hx : MemAt P x) (hy : MemAt P y) :
    MemAt P (x * y) := by
  obtain ⟨a, s, hs, ha⟩ := hx
  obtain ⟨b, t, ht, hb⟩ := hy
  refine ⟨a * b, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
  rw [map_mul, map_mul, ← ha, ← hb]; ring

/-- Clause 2 of `IsKrullDomainPred` ("`R` is the intersection of the `R_P`"), stated in an
arbitrary `R`-algebra `K`; for `K` a field of fractions of `R` this is the real content. -/
def IsKrullInter (R : Type u) [CommRing R] (K : Type u) [CommRing K] [Algebra R K] : Prop :=
  ∀ x : K, (∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → MemAt P x) →
    ∃ r : R, algebraMap R K r = x

theorem memAt_algEquiv {R : Type u} [CommRing R] {K L : Type u} [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L) (P : Ideal R) (x : K) :
    MemAt P (e x) ↔ MemAt P x := by
  constructor
  · rintro ⟨a, s, hs, h⟩
    refine ⟨a, s, hs, e.injective ?_⟩
    rw [map_mul, AlgEquiv.commutes, AlgEquiv.commutes, h]
  · rintro ⟨a, s, hs, h⟩
    refine ⟨a, s, hs, ?_⟩
    rw [← AlgEquiv.commutes e s, ← map_mul, h, AlgEquiv.commutes]

theorem IsKrullInter.of_algEquiv {R : Type u} [CommRing R] {K L : Type u} [CommRing K]
    [CommRing L] [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L) (h : IsKrullInter R K) :
    IsKrullInter R L := by
  intro x hx
  obtain ⟨r, hr⟩ := h (e.symm x) fun P hP hh => (memAt_algEquiv e.symm P x).mpr (hx P hP hh)
  exact ⟨r, by rw [← e.commutes r, hr, e.apply_symm_apply]⟩

/-- Clause 2 may be checked in *any* field of fractions: the canonical `FractionRing R` and any
other `K` are `R`-algebra isomorphic. -/
theorem isKrullInter_fractionRing {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [CommRing K]
    [Algebra R K] [IsFractionRing R K] (h : IsKrullInter R (FractionRing R)) :
    IsKrullInter R K :=
  h.of_algEquiv (IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) K)

theorem isKrullInter_fractionRing' {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [CommRing K]
    [Algebra R K] [IsFractionRing R K] (h : IsKrullInter R K) :
    IsKrullInter R (FractionRing R) :=
  h.of_algEquiv (IsLocalization.algEquiv (nonZeroDivisors R) K (FractionRing R))

/-! ### The key clearing-denominators step -/

/-- **The heart of "a localization of a Krull domain is Krull".**

Let `R` be a Krull domain and `S` a submonoid.  If `x ∈ Frac R` lies in `R_P` for every height-one
prime `P` *disjoint from* `S`, then `s·x ∈ R` for some `s ∈ S`.

Classical proof (Matsumura, *Commutative Ring Theory*, Thm. 12.1; Bourbaki, *Commutative Algebra*
Ch. VII §1 no. 4 Prop. 6): write `x = a₀/b₀`.  Only the finitely many height-one primes `P`
containing `b₀` and meeting `S` are problematic; at each of those pick `t_P ∈ P ∩ S` and,
using that `R_P` is a DVR, an exponent `n_P` with `b₀ ∣ t_P ^ n_P` in `R_P`
(`exists_pow_mul_eq_of_mem`).  Then `s := ∏ t_P ^ n_P ∈ S` works: at every height-one prime `P`,
`s·x ∈ R_P` — for the three reasons "`x ∈ R_P` by hypothesis", "`b₀ ∉ P`", and
"`b₀ ∣ s` in `R_P`" — so `s·x ∈ ⋂_P R_P = R` by `R`'s own second Krull clause. -/
theorem exists_mem_of_forall_disjoint {R : Type u} [CommRing R] [IsDomain R]
    (hK : IsKrullDomainPred R) (S : Submonoid R) (x : FractionRing R)
    (hx : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 → Disjoint (S : Set R) (P : Set R) →
      MemAt P x) :
    ∃ r s : R, s ∈ S ∧
      x * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) r := by
  classical
  obtain ⟨⟨a₀, b₀⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb₀ : (b₀ : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b₀
  set E : Set (Ideal R) :=
    {P | P.IsPrime ∧ P.height = 1 ∧ (b₀ : R) ∈ P ∧ ¬ Disjoint (S : Set R) (P : Set R)}
  have hEfin : E.Finite := (hK.2.2 (b₀ : R) hb₀).subset fun P hP => ⟨hP.1, hP.2.1, hP.2.2.1⟩
  have hchoice : ∀ P : Ideal R, ∃ v : R, v ∈ S ∧ (P ∈ E →
      ∃ c d : R, d ∉ P ∧ v * d = (b₀ : R) * c) := by
    intro P
    by_cases hPE : P ∈ E
    · obtain ⟨hPp, hPh, hPb, hPnd⟩ := hPE
      obtain ⟨t, htS, htP⟩ := Set.not_disjoint_iff.mp hPnd
      have : P.IsPrime := hPp
      obtain ⟨n, c, d, hd, hcd⟩ := exists_pow_mul_eq_of_mem (hK.1 P hPp hPh) hb₀ htP
      exact ⟨t ^ n, pow_mem htS n, fun _ => ⟨c, d, hd, hcd⟩⟩
    · exact ⟨1, one_mem S, fun h => absurd h hPE⟩
  choose u huS hu using hchoice
  set s : R := ∏ P ∈ hEfin.toFinset, u P
  have key : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 →
      MemAt P (x * algebraMap R (FractionRing R) s) := by
    intro P hP hh
    by_cases hd : Disjoint (S : Set R) (P : Set R)
    · exact MemAt.mul hP (hx P hP hh hd) (memAt_algebraMap hP _)
    by_cases hbP : (b₀ : R) ∈ P
    · obtain ⟨c, d, hdP, hcd⟩ := hu P ⟨hP, hh, hbP, hd⟩
      obtain ⟨w, hw⟩ : u P ∣ s :=
        Finset.dvd_prod_of_mem u (hEfin.mem_toFinset.mpr ⟨hP, hh, hbP, hd⟩)
      refine ⟨a₀ * (c * w), d, hdP, ?_⟩
      have hsd : s * d = (b₀ : R) * (c * w) := by rw [hw, mul_right_comm, hcd]; ring
      calc x * algebraMap R (FractionRing R) s * algebraMap R (FractionRing R) d
          = x * algebraMap R (FractionRing R) (s * d) := by rw [map_mul]; ring
        _ = x * algebraMap R (FractionRing R) ((b₀ : R) * (c * w)) := by rw [hsd]
        _ = x * algebraMap R (FractionRing R) (b₀ : R) *
              algebraMap R (FractionRing R) (c * w) := by rw [map_mul]; ring
        _ = algebraMap R (FractionRing R) a₀ *
              algebraMap R (FractionRing R) (c * w) := by rw [hab]
        _ = algebraMap R (FractionRing R) (a₀ * (c * w)) := by simp [map_mul]
    · exact MemAt.mul hP ⟨a₀, (b₀ : R), hbP, hab⟩ (memAt_algebraMap hP _)
  obtain ⟨r, hr⟩ := hK.2.1 (x * algebraMap R (FractionRing R) s) key
  exact ⟨r, s, Submonoid.prod_mem S fun P _ => huS P, hr.symm⟩

/-! ### A localization of a Krull domain is a Krull domain -/

/-- **A localization of a Krull domain is a Krull domain.**  Matsumura, *Commutative Ring Theory*,
Thm. 12.1; Bourbaki, *Commutative Algebra* Ch. VII §1 no. 4 Prop. 6; Fossum, *The Divisor Class
Group of a Krull Domain*, Prop. 1.4.

All three clauses of `IsKrullDomainPred` go through the prime correspondence
`IsLocalization.orderIsoOfPrime`, which preserves `Ideal.height`
(`height_comap_of_isLocalization`):

* the localization of `S⁻¹R` at a height-one prime `Q` is the localization of `R` at the
  height-one prime `Q ∩ R` (`IsLocalization.localizationLocalizationAtPrimeIsoLocalization`),
  hence a DVR;
* the intersection clause is `exists_mem_of_forall_disjoint`, the one genuinely new argument;
* an element `t = a/m` of `S⁻¹R` lies in `Q` iff `a ∈ Q ∩ R`, so its height-one support
  injects into that of `a`. -/
theorem isKrullDomainPred_localization {R : Type u} [CommRing R] [IsDomain R] (S : Submonoid R)
    (hS : (0 : R) ∉ S) [IsDomain (Localization S)] (hK : IsKrullDomainPred R) :
    IsKrullDomainPred (Localization S) := by
  classical
  have hle : S ≤ nonZeroDivisors R := fun s hs =>
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hS (h ▸ hs)
  let : Algebra (Localization S) (FractionRing R) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization S) (FractionRing R) S
      (nonZeroDivisors R) hle
  have : IsScalarTower R (Localization S) (FractionRing R) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization S) (FractionRing R) S
      (nonZeroDivisors R) hle
  have : IsFractionRing (Localization S) (FractionRing R) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S (Localization S) (FractionRing R)
  have hginj : Function.Injective (algebraMap R (Localization S)) :=
    IsLocalization.injective _ hle
  refine ⟨?_, ?_, ?_⟩
  · -- 1) localizations at height-one primes are DVRs
    intro Q hQ hht
    have : Q.IsPrime := hQ
    have hP : (Q.comap (algebraMap R (Localization S))).IsPrime := hQ.comap _
    have hPh : (Q.comap (algebraMap R (Localization S))).height = 1 := by
      rw [height_comap_of_isLocalization S Q]; exact hht
    have := hK.1 _ hP hPh
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization S Q).toRingEquiv
  · -- 2) the intersection clause
    refine isKrullInter_fractionRing' (R := Localization S) (FractionRing R) ?_
    intro y hy
    have htower : ∀ z : R, algebraMap R (FractionRing R) z =
        algebraMap (Localization S) (FractionRing R) (algebraMap R (Localization S) z) :=
      fun z => IsScalarTower.algebraMap_apply R (Localization S) (FractionRing R) z
    have hy' : ∀ P : Ideal R, ∀ _ : P.IsPrime, P.height = 1 →
        Disjoint (S : Set R) (P : Set R) → MemAt P y := by
      intro P hPp hPh hdisj
      have : P.IsPrime := hPp
      have hQp : (P.map (algebraMap R (Localization S))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint S _ P hPp hdisj
      have hQc : (P.map (algebraMap R (Localization S))).comap
          (algebraMap R (Localization S)) = P :=
        IsLocalization.under_map_of_isPrime_disjoint S _ hPp hdisj
      have hQh : (P.map (algebraMap R (Localization S))).height = 1 := by
        rw [← height_comap_of_isLocalization S (P.map (algebraMap R (Localization S))), hQc]
        exact hPh
      obtain ⟨a, s, hsQ, hEq⟩ := hy _ hQp hQh
      obtain ⟨⟨a', m⟩, ha⟩ := IsLocalization.surj S a
      obtain ⟨⟨s', m'⟩, hs⟩ := IsLocalization.surj S s
      have hs'P : s' ∉ P := by
        intro hmem
        have h1 : algebraMap R (Localization S) s' ∈ P.map (algebraMap R (Localization S)) :=
          Ideal.mem_map_of_mem _ hmem
        rw [← hs] at h1
        rcases hQp.mem_or_mem h1 with h2 | h2
        · exact hsQ h2
        · exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ h2
            (IsLocalization.map_units (Localization S) m'))
      refine ⟨a' * (m' : R), s' * (m : R), fun hc => (hPp.mem_or_mem hc).elim hs'P
        (fun hm => Set.disjoint_left.mp hdisj m.property hm), ?_⟩
      rw [htower (s' * (m : R)), htower (a' * (m' : R)), map_mul, map_mul, map_mul, map_mul]
      calc y * (algebraMap (Localization S) (FractionRing R)
              (algebraMap R (Localization S) s') *
            algebraMap (Localization S) (FractionRing R) (algebraMap R (Localization S) (m : R)))
          = y * algebraMap (Localization S) (FractionRing R) s *
              (algebraMap (Localization S) (FractionRing R)
                  (algebraMap R (Localization S) (m' : R)) *
                algebraMap (Localization S) (FractionRing R)
                  (algebraMap R (Localization S) (m : R))) := by
            rw [← hs, map_mul]; ring
        _ = algebraMap (Localization S) (FractionRing R) a *
              (algebraMap (Localization S) (FractionRing R)
                  (algebraMap R (Localization S) (m' : R)) *
                algebraMap (Localization S) (FractionRing R)
                  (algebraMap R (Localization S) (m : R))) := by rw [hEq]
        _ = algebraMap (Localization S) (FractionRing R)
                (a * algebraMap R (Localization S) (m : R)) *
              algebraMap (Localization S) (FractionRing R)
                (algebraMap R (Localization S) (m' : R)) := by rw [map_mul]; ring
        _ = algebraMap (Localization S) (FractionRing R)
                (algebraMap R (Localization S) a') *
              algebraMap (Localization S) (FractionRing R)
                (algebraMap R (Localization S) (m' : R)) := by rw [ha]
    obtain ⟨r, t, htS, hrt⟩ := exists_mem_of_forall_disjoint hK S y hy'
    have ht0 : algebraMap R (FractionRing R) t ≠ 0 := by
      refine fun h => hS ?_
      have : t = 0 := IsFractionRing.injective R (FractionRing R) (by simpa using h)
      exact this ▸ htS
    refine ⟨IsLocalization.mk' (Localization S) r ⟨t, htS⟩, ?_⟩
    refine mul_right_cancel₀ ht0 ?_
    rw [hrt, htower t, htower r, ← map_mul,
      IsLocalization.mk'_spec (Localization S) r ⟨t, htS⟩]
  · -- 3) finite height-one support
    intro t ht
    obtain ⟨⟨a, m⟩, hma⟩ := IsLocalization.surj S t
    have hm0 : algebraMap R (Localization S) (m : R) ≠ 0 := fun h => hS (by
      have : (m : R) = 0 := hginj (by simpa using h)
      exact this ▸ m.property)
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at hma
      rcases mul_eq_zero.mp hma with h1 | h1
      · exact ht h1
      · exact hm0 h1
    refine Set.Finite.of_finite_image (f := fun Q => Q.comap (algebraMap R (Localization S)))
      ((hK.2.2 a ha0).subset ?_) ?_
    · rintro _ ⟨Q, ⟨hQp, hQh, hQt⟩, rfl⟩
      have : Q.IsPrime := hQp
      refine ⟨hQp.comap _, ?_, ?_⟩
      · rw [height_comap_of_isLocalization S Q]; exact hQh
      · change algebraMap R (Localization S) a ∈ Q
        rw [← hma]
        exact Ideal.mul_mem_right _ _ hQt
    · exact fun Q _ Q' _ h => (IsLocalization.orderEmbedding S (Localization S)).injective h

/-- In a Krull domain, a nonzero non-unit lies in some height-one prime (clause 2 applied to
`1 / a`). -/
theorem exists_height_one_mem {V : Type u} [CommRing V] [IsDomain V] (hK : IsKrullDomainPred V)
    {a : V} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ Q : Ideal V, ∃ _ : Q.IsPrime, Q.height = 1 ∧ a ∈ Q := by
  by_contra hcon
  push Not at hcon
  set K := FractionRing V
  have ha' : algebraMap V K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr ha
  obtain ⟨r, hr⟩ := hK.2.1 (algebraMap V K a)⁻¹ fun Q hQ hht =>
    ⟨1, a, hcon Q hQ hht, by rw [map_one, inv_mul_cancel₀ ha']⟩
  apply hu
  refine isUnit_iff_exists_inv.mpr ⟨r, IsFractionRing.injective V K ?_⟩
  rw [map_mul, hr, mul_inv_cancel₀ ha', map_one]

end KrullLoc

end DartLean
