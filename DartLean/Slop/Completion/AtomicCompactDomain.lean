module

public import DartLean.Slop.Completion.AB5StarRing
public import DartLean.Slop.Completion.MaximalRingJ1
public import DartLean.Slop.Excellence.J2LocalDomainDVR
public import TauCeti.RingTheory.DedekindDomain.IntegralClosure

@[expose] public section

/-! # Atomic compact domains and their separation primes

A linearly compact (AB5*) local domain has linearly compact localizations; when
the conductor of the localization vanishes every ideal of it is finitely
generated, and a nonzero conductor element embeds it into the ring itself.
These are the localizations, the leading-grade filtration of a subring of a
discrete valuation ring, the finitely generated coefficient algebras over
bounded grades, the dominating discrete valuation ring of a Noetherian local
domain, and the nonattained separation argument for the separation prime.

-/

-- (merged from DartLean/Slop/Completion/AtomicCompactDomain.lean)

section

namespace DartLean

/-! # Localizations of linearly compact domains

Linear compactness distributes joins over downward-directed intersections. In a local ring
this rules out a sequence of generators each chosen outside the span of its predecessors and
sufficiently far down a separated directed family. For the family of principal denominator
ideals, this shows that every ideal of the localization is finitely generated when the
conductor vanishes. A nonzero conductor element instead embeds the localization as a submodule
of the original ring.
-/

open scoped nonZeroDivisors

namespace AtomicCompactDomain

variable {R : Type*} [CommRing R]

/-- Every ideal is closed with respect to a separated downward-directed family of ideals. -/
theorem mem_of_forall_mem_sup (hab : IsAB5Star R R) {ι : Type*} (F : ι → Ideal R)
    (hF : Directed (· ≥ ·) F) (hsep : ⨅ i, F i = ⊥) (J : Ideal R) {x : R}
    (hx : ∀ i, x ∈ J ⊔ F i) : x ∈ J := by
  have hdir : DirectedOn (· ≥ ·) (Set.range F) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hi, hj⟩ := hF i j
    exact ⟨F k, ⟨k, rfl⟩, hi, hj⟩
  have h := hab J (Set.range F) hdir
  rw [iInf_range, sInf_range, hsep, sup_bot_eq] at h
  exact h ((Submodule.mem_iInf _).mpr hx)

/-- In a local AB5* ring a separated downward-directed family eventually cuts any ideal
inside a finitely generated subideal. -/
theorem exists_fg_inf_le [IsLocalRing R] (hab : IsAB5Star R R) {ι : Type*} [Nonempty ι]
    (F : ι → Ideal R) (hF : Directed (· ≥ ·) F) (hsep : ⨅ i, F i = ⊥) (J : Ideal R) :
    ∃ i, ∃ J₀ : Ideal R, J₀.FG ∧ J₀ ≤ J ∧ J ⊓ F i ≤ J₀ := by
  classical
  by_contra! h
  have pick (i : ι) (s : Finset R) (hs : (s : Set R) ⊆ J) :
      ∃ (y : R) (k : ι), y ∈ J ⊓ F i ∧ F k ≤ F i ∧ y ∉ Ideal.span (s : Set R) ⊔ F k := by
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp
      (h i (Ideal.span (s : Set R)) ⟨s, rfl⟩ (Ideal.span_le.mpr hs))
    have hex : ∃ k, y ∉ Ideal.span (s : Set R) ⊔ F k := by
      by_contra! ha
      exact hy' (mem_of_forall_mem_sup hab F hF hsep _ ha)
    obtain ⟨k, hk⟩ := hex
    obtain ⟨l, hli, hlk⟩ := hF i k
    exact ⟨y, l, hy, hli, fun hey => hk (sup_le_sup_left hlk _ hey)⟩
  choose g k hg hk hnot using pick
  let seq : ℕ → ι × {s : Finset R // (s : Set R) ⊆ J} :=
    Nat.rec (Classical.choice ‹Nonempty ι›, ⟨∅, by simp⟩)
      (fun _ q => (k q.1 q.2.val q.2.property,
        ⟨insert (g q.1 q.2.val q.2.property) q.2.val, by
          rw [Finset.coe_insert]
          exact Set.insert_subset (hg _ _ q.2.property).1 q.2.property⟩))
  let y (n : ℕ) := g (seq n).1 (seq n).2.val (seq n).2.property
  have hseq (n : ℕ) : ((seq n).2.val : Set R) = y '' Set.Iio n := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change ((insert (y n) (seq n).2.val : Finset R) : Set R) = _
      rw [Finset.coe_insert, ih]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, rfl⟩
        · exact Or.inl rfl
  have hm : Antitone fun n => F (seq n).1 :=
    antitone_nat_of_succ_le fun n => hk _ _ (seq n).2.property
  refine AB5Ring.not_antichain hab y fun n hn => hnot (seq n).1 _ (seq n).2.property ?_
  refine (Ideal.span_le.mpr ?_) hn
  rintro _ ⟨m, hm', rfl⟩
  rcases lt_or_gt_of_ne hm' with hlt | hgt
  · exact Ideal.mem_sup_left (Ideal.subset_span ((hseq n).symm ▸ ⟨m, hlt, rfl⟩))
  · exact Ideal.mem_sup_right (hm (Nat.succ_le_of_lt hgt) (hg (seq m).1 _ (seq m).2.property).2)

/-- The principal ideals of the denominators are downward directed. -/
theorem directed_denominator (T : Submonoid R) :
    Directed (· ≥ ·) (fun t : T => Ideal.span {(t : R)}) := by
  intro s t
  exact ⟨s * t, Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _),
    Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)⟩

/-- If the intersection of principal denominator ideals is zero, the localization is
Noetherian. -/
theorem isNoetherianRing_localization [IsLocalRing R] (hab : IsAB5Star R R)
    (T : Submonoid R) (hT : ⨅ t : T, Ideal.span {(t : R)} = ⊥)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization T S] : IsNoetherianRing S := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let f := algebraMap R S
  obtain ⟨t, J₀, hfg, hj, hcut⟩ :=
    exists_fg_inf_le hab _ (directed_denominator T) hT (J.comap f)
  have heq : J = J₀.map f := by
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr hj)
    rw [← IsLocalization.map_under T S J, Ideal.map_le_iff_le_comap]
    intro x hx
    have ht : (t : R) * x ∈ J₀ := hcut
      ⟨Ideal.mul_mem_left _ _ hx, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
    have hm := Ideal.mem_map_of_mem f ht
    rw [map_mul] at hm
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S t)).mp hm
  rw [heq]
  exact hfg.map f

/-- Multiplication by a nonzero common multiple of the denominators embeds the localization
into the original ring, preserving linear compactness. -/
theorem isLinearlyCompact_localization [IsDomain R] (hlc : IsLinearlyCompact R R)
    (T : Submonoid R) (hT : T ≤ R⁰) {d : R} (hd : d ≠ 0)
    (hdiv : ∀ t : T, (t : R) ∣ d)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization T S] :
    IsLinearlyCompact S S := by
  let f : R →ₗ[R] S := Algebra.linearMap R S
  have hf : Function.Injective f := IsLocalization.injective S hT
  let : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hT
  let g : S →ₗ[R] S := (LinearMap.mulLeft S (f d)).restrictScalars R
  have hg : Function.Injective g := mul_right_injective₀ (show f d ≠ 0 from
    fun he => hd (hf (he.trans (map_zero f).symm)))
  have hrange (s : S) : g s ∈ LinearMap.range f := by
    obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective T s
    obtain ⟨q, hq⟩ := hdiv t
    refine ⟨q * r, ?_⟩
    change algebraMap R S (q * r) = algebraMap R S d * IsLocalization.mk' S r t
    rw [hq, mul_comm (t : R) q, map_mul, map_mul, mul_assoc, IsLocalization.mk'_spec']
  let k : S →ₗ[R] R := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    (g.codRestrict (LinearMap.range f) hrange)
  have hk : Function.Injective k := (LinearEquiv.ofInjective f hf).symm.injective.comp
    (fun _ _ he => hg (congrArg Subtype.val he))
  exact ((hlc.of_le (LinearMap.range k)).of_surjective
    (LinearEquiv.ofInjective k hk).symm.toLinearMap
    (LinearEquiv.ofInjective k hk).symm.surjective).of_restrictScalars


open IsLocalRing MaximalRing

theorem powInf_ne_bot_of_dvd {a b : R} (h : a ∣ b) (hb : powInf b ≠ ⊥) :
    powInf a ≠ ⊥ := by
  refine fun ha => hb (eq_bot_iff.mpr fun x hx => ha ▸ ?_)
  exact mem_powInf.mpr fun n => Ideal.mem_span_singleton.mpr
    ((pow_dvd_pow_of_dvd h n).trans (Ideal.mem_span_singleton.mp (mem_powInf.mp hx n)))

/-- The nonzero elements with nonzero intersection of their principal powers. -/
def deepDenominators (R : Type*) [CommRing R] [IsDomain R] : Submonoid R where
  carrier := {x | powInf x ≠ ⊥}
  one_mem' := by
    intro h
    exact one_ne_zero (Ideal.mem_bot.mp (show 1 ∈ (⊥ : Ideal R) from h ▸
      mem_powInf.mpr fun n => by simp))
  mul_mem' {s t} hs ht := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    refine fun h => mul_ne_zero ha0 hb0 (Ideal.mem_bot.mp (h ▸ ?_))
    exact mem_powInf.mpr fun n => Ideal.mem_span_singleton.mpr (by
      rw [mul_pow]
      exact mul_dvd_mul (Ideal.mem_span_singleton.mp (mem_powInf.mp ha n))
        (Ideal.mem_span_singleton.mp (mem_powInf.mp hb n)))

theorem deep_nonzero [IsDomain R] (s : deepDenominators R) : (s : R) ≠ 0 := by
  intro he
  exact s.property (eq_bot_iff.mpr ((iInf_le _ 1).trans (by simp [he])))

private theorem powInf_map_ne_bot {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {x : R} (hx : powInf x ≠ ⊥) : powInf (f x) ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  refine fun h => ha0 (hf ((Ideal.mem_bot.mp (h ▸ ?_)).trans (map_zero f).symm))
  exact mem_powInf.mpr fun n => Ideal.mem_span_singleton.mpr (by
    rw [← map_pow]
    exact f.map_dvd (Ideal.mem_span_singleton.mp (mem_powInf.mp ha n)))

/-- Localizing at a separating element gives a Noetherian ring. -/
theorem isNoetherianRing_away [IsLocalRing R] (hab : IsAB5Star R R) {a : R}
    (ha : powInf a = ⊥) : IsNoetherianRing (Localization.Away a) := by
  refine isNoetherianRing_localization hab (Submonoid.powers a) ?_ _
  refine eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr ?_
  have h : x ∈ powInf a := mem_powInf.mpr fun n =>
    (Submodule.mem_iInf _).mp hx ⟨a ^ n, n, rfl⟩
  exact Ideal.mem_bot.mp (ha ▸ h)

variable [IsDomain R]

/-- Every prime containing a deep denominator contains every separating element. -/
theorem mem_prime_of_deep_mem [IsLocalRing R] (hab : IsAB5Star R R) {a : R}
    (ha : powInf a = ⊥) {P : Ideal R} [P.IsPrime]
    (s : deepDenominators R) (hs : (s : R) ∈ P) : a ∈ P := by
  by_contra haP
  have ha0 : a ≠ 0 := fun h => haP (h ▸ P.zero_mem)
  let A := Localization.Away a
  let f : R →+* A := algebraMap R A
  have hD : IsDomain A := Localization.Away.isDomain ha0
  have hN : IsNoetherianRing A := isNoetherianRing_away hab ha
  have hsep : powInf (f s) ≠ ⊥ := powInf_map_ne_bot f
    (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)) s.property
  have hu : IsUnit (f s) := by
    by_contra hnu
    apply hsep
    simp_rw [powInf, ← Ideal.span_singleton_pow]
    exact Ideal.iInf_pow_eq_bot_of_isDomain _ (fun h => hnu (Ideal.span_singleton_eq_top.mp h))
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := A) (x := a)).mp hu
  exact haP (‹P.IsPrime›.mem_of_pow_mem n ((Ideal.span_singleton_le_iff_mem P).mpr hs
    (Ideal.mem_span_singleton.mpr hn)))

theorem chart_isLocalRing (hab : IsAB5Star R R) (s : deepDenominators R) :
    IsLocalRing (Localization.Away (s : R)) := by
  have : IsDomain (Localization.Away (s : R)) := Localization.Away.isDomain (deep_nonzero s)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.property
  exact AB5Ring.isLocalRing_of_isDomain (AB5Ring.isAB5Star_away hab hd0 (deep_nonzero s) hd)

/-- The maximal ideal of the localization at a deep denominator contracted to the base. -/
def chartPrime (hab : IsAB5Star R R) (s : deepDenominators R) : Ideal R :=
  letI := chart_isLocalRing hab s
  (maximalIdeal (Localization.Away (s : R))).comap (algebraMap R _)

theorem chartPrime_isPrime (hab : IsAB5Star R R) (s : deepDenominators R) :
    (chartPrime hab s).IsPrime := by
  unfold chartPrime
  exact Ideal.comap_isPrime _ _

theorem not_mem_chartPrime_iff (hab : IsAB5Star R R) (s : deepDenominators R) (a : R) :
    a ∉ chartPrime hab s ↔ ∃ n : ℕ, a ∣ (s : R) ^ n := by
  classical
  let := chart_isLocalRing hab s
  change (¬ algebraMap R (Localization.Away (s : R)) a ∈
    maximalIdeal (Localization.Away (s : R))) ↔ _
  rw [IsLocalRing.notMem_maximalIdeal]
  exact IsLocalization.Away.algebraMap_isUnit_iff (S := Localization.Away (s : R)) _

theorem chartPrime_le_of_dvd (hab : IsAB5Star R R) {s t : deepDenominators R}
    (h : (s : R) ∣ (t : R)) : chartPrime hab t ≤ chartPrime hab s := by
  intro x hx
  by_contra hxs
  obtain ⟨n, hn⟩ := (not_mem_chartPrime_iff hab s x).mp hxs
  exact (not_mem_chartPrime_iff hab t x).mpr ⟨n, hn.trans (pow_dvd_pow_of_dvd h n)⟩ hx

theorem chartPrime_directed (hab : IsAB5Star R R) :
    Directed (· ≥ ·) (chartPrime hab) := fun s t =>
  ⟨s * t, chartPrime_le_of_dvd hab (dvd_mul_right _ _),
    chartPrime_le_of_dvd hab (dvd_mul_left _ _)⟩

/-- The separating elements form the intersection of the contracted maximal ideals. -/
def separationPrime (hab : IsAB5Star R R) : Ideal R := ⨅ s, chartPrime hab s

theorem mem_separationPrime_iff (hab : IsAB5Star R R) (a : R) :
    a ∈ separationPrime hab ↔ powInf a = ⊥ := by
  change (a ∈ ⨅ s, chartPrime hab s) ↔ _
  rw [Submodule.mem_iInf]
  constructor
  · intro h
    by_contra ha
    exact (not_mem_chartPrime_iff hab ⟨a, ha⟩ a).mpr ⟨1, by simp⟩ (h ⟨a, ha⟩)
  · intro ha s
    by_contra hs
    obtain ⟨n, hn⟩ := (not_mem_chartPrime_iff hab s a).mp hs
    have hpow : powInf ((s : R) ^ n) ≠ ⊥ := (s ^ n).property
    exact powInf_ne_bot_of_dvd hn hpow ha

theorem separationPrime_isPrime (hab : IsAB5Star R R) : (separationPrime hab).IsPrime := by
  refine ⟨fun h => (chartPrime_isPrime hab 1).ne_top ?_, fun {a b} hp => ?_⟩
  · exact top_le_iff.mp (h ▸ iInf_le _ (1 : deepDenominators R))
  by_contra! h
  obtain ⟨s, hs⟩ : ∃ s, a ∉ chartPrime hab s := by
    simpa [separationPrime, Submodule.mem_iInf] using h.1
  obtain ⟨t, ht⟩ : ∃ t, b ∉ chartPrime hab t := by
    simpa [separationPrime, Submodule.mem_iInf] using h.2
  obtain ⟨k, hks, hkt⟩ := chartPrime_directed hab s t
  exact ((chartPrime_isPrime hab k).mem_or_mem ((iInf_le (chartPrime hab) k : separationPrime hab ≤ _) hp)).elim
    (fun ha => hs (hks ha)) (fun hb => ht (hkt hb))


theorem chartPrime_le_of_not_mem (hab : IsAB5Star R R) (s : deepDenominators R)
    (p : PrimeSpectrum R) (hs : (s : R) ∉ p.asIdeal) : p.asIdeal ≤ chartPrime hab s := by
  intro a ha
  by_contra hq
  obtain ⟨n, hn⟩ := (not_mem_chartPrime_iff hab s a).mp hq
  exact hs (p.isPrime.mem_of_pow_mem n ((Ideal.span_singleton_le_iff_mem p.asIdeal).mpr ha
    (Ideal.mem_span_singleton.mpr hn)))

theorem regular_le_separationPrime (hab : IsAB5Star R R) (p : PrimeSpectrum R)
    (hp : p ∈ regularLocus R) : p.asIdeal ≤ separationPrime hab := by
  refine le_iInf fun s => chartPrime_le_of_not_mem hab s p ?_
  exact fun hs => notMem_regularLocus (deep_nonzero s) s.property p hs hp

theorem separationPrime_le_of_not_le (hab : IsAB5Star R R) (p : PrimeSpectrum R)
    (hp : ¬ p.asIdeal ≤ separationPrime hab) : separationPrime hab ≤ p.asIdeal := by
  let : IsLocalRing R := AB5Ring.isLocalRing_of_isDomain hab
  obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp hp
  exact fun a ha => mem_prime_of_deep_mem hab
    ((mem_separationPrime_iff hab a).mp ha) ⟨s, fun hz => hs' ((mem_separationPrime_iff hab s).mpr hz)⟩ hs

/-- The common conductor of the separating localization, viewed in the original ring. -/
def conductor (R : Type*) [CommRing R] [IsDomain R] : Ideal R :=
  ⨅ s : deepDenominators R, Ideal.span {(s : R)}

theorem mem_conductor_iff (d : R) :
    d ∈ conductor R ↔ ∀ s : deepDenominators R, (s : R) ∣ d := by
  simp only [conductor, Submodule.mem_iInf, Ideal.mem_span_singleton]

theorem conductor_ne_bot_of_attained (hab : IsAB5Star R R) (s : deepDenominators R)
    (hs : chartPrime hab s = separationPrime hab) : conductor R ≠ ⊥ := by
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.property
  refine fun he => hd0 (Ideal.mem_bot.mp (he ▸ (mem_conductor_iff d).mpr ?_))
  intro t
  have ht : (t : R) ∉ chartPrime hab s := by
    rw [hs, mem_separationPrime_iff]
    exact t.property
  obtain ⟨n, hn⟩ := (not_mem_chartPrime_iff hab s t).mp ht
  exact hn.trans (Ideal.mem_span_singleton.mp (mem_powInf.mp hd n))

private theorem exists_cleared_fraction
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization (deepDenominators R) S] {d : R}
    (hd : d ∈ conductor R) (x : S) :
    ∃ a : R, algebraMap R S a = algebraMap R S d * x := by
  obtain ⟨⟨z, t⟩, rfl⟩ := IsLocalization.mk'_surjective (deepDenominators R) x
  obtain ⟨q, hq⟩ := (mem_conductor_iff d).mp hd t
  refine ⟨q * z, ?_⟩
  rw [hq, mul_comm (t : R) q, map_mul, map_mul, mul_assoc, IsLocalization.mk'_spec']

theorem isRegularLocusOpen_of_nonzero_conductor (hlc : IsLinearlyCompact R R)
    (hC : conductor R ≠ ⊥) {S : Type*} [CommRing S] [Algebra R S]
    [IsLocalization (deepDenominators R) S] : IsOpen (regularLocus S) := by
  have hT : deepDenominators R ≤ R⁰ := fun s hs =>
    mem_nonZeroDivisors_of_ne_zero (deep_nonzero ⟨s, hs⟩)
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hT
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hLC : IsLinearlyCompact S S :=
    isLinearlyCompact_localization hlc _ hT hd0 ((mem_conductor_iff d).mp hd) S
  by_cases hn : IsNoetherianRing S
  · exact isOpen_regularLocus_of_isNoetherianRing hLC
  let : IsLocalRing S := isLocalRing_of_isLinearlyCompact hLC
  have hsep (x : S) (hx0 : x ≠ 0) (hxu : ¬ IsUnit x) : powInf x = ⊥ := by
    let f := algebraMap R S
    obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective (deepDenominators R) x
    have hassoc : Associated (IsLocalization.mk' S r t) (f r) := by
      rw [← IsLocalization.mk'_spec S r t]
      exact associated_mul_unit_right _ _ (IsLocalization.map_units S t)
    have hr : powInf r = ⊥ := by
      by_contra! hr'
      exact hxu (hassoc.symm.isUnit
        (IsLocalization.map_units S (⟨r, hr'⟩ : deepDenominators R)))
    have hpow : powInf (IsLocalization.mk' S r t) = powInf (f r) := by
      unfold powInf
      congr 1
      funext n
      exact Ideal.span_singleton_eq_span_singleton.mpr
        hassoc.pow_pow
    rw [hpow, eq_bot_iff]
    intro y hy
    have hf : Function.Injective f := IsLocalization.injective S hT
    obtain ⟨a, ha⟩ := exists_cleared_fraction hd y
    have hmem : a ∈ powInf r := mem_powInf.mpr fun n => by
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (mem_powInf.mp hy n)
      obtain ⟨b, hb⟩ := exists_cleared_fraction hd z
      refine Ideal.mem_span_singleton.mpr ⟨b, hf ?_⟩
      change f a = f (r ^ n * b)
      rw [ha, map_mul, hb, map_pow, hz]
      ring
    have ha0 := Ideal.mem_bot.mp (hr ▸ hmem)
    exact Ideal.mem_bot.mpr ((mul_eq_zero.mp (show f d * y = 0 by rw [← ha, ha0, map_zero])).resolve_left
      ((map_ne_zero_iff f hf).mpr hd0))
  have := finite_primeSpectrum hLC hsep hn
  exact isOpen_regularLocus_of_finite

private theorem range_localization_comap {S : Type*} [CommRing S] [Algebra R S]
    [IsLocalization (deepDenominators R) S] (hab : IsAB5Star R R) :
    Set.range (PrimeSpectrum.comap (algebraMap R S)) =
      {p | p.asIdeal ≤ separationPrime hab} := by
  rw [PrimeSpectrum.localization_comap_range S (deepDenominators R)]
  ext p
  simp only [Set.mem_ofPred_eq, Set.disjoint_left]
  constructor
  · intro h a ha
    rw [mem_separationPrime_iff]
    by_contra hz
    exact h hz ha
  · exact fun h a ha hp => ha ((mem_separationPrime_iff hab a).mp (h hp))

private theorem preimage_regularLocus {S : Type*} [CommRing S] [Algebra R S]
    [IsLocalization (deepDenominators R) S] :
    PrimeSpectrum.comap (algebraMap R S) ⁻¹' regularLocus R = regularLocus S := by
  simpa only [regularLocus_eq_tauCeti] using
    (Submonoid.preimage_comap_regularLocus (R := R) (S := S) (deepDenominators R))

/-- If the separation prime is the maximal ideal of a principal chart,
the regular locus pulls back from that open chart. -/
theorem isOpen_regularLocus_of_attained (hlc : IsLinearlyCompact R R) (s : deepDenominators R)
    (hs : chartPrime hlc.isAB5Star s = separationPrime hlc.isAB5Star) : IsOpen (regularLocus R) := by
  let S := Localization (deepDenominators R)
  let f : R →+* S := algebraMap R S
  let φ := PrimeSpectrum.comap f
  have hrange : Set.range φ = (PrimeSpectrum.basicOpen (s : R) : Set (PrimeSpectrum R)) := by
    rw [range_localization_comap hlc.isAB5Star]
    ext p
    change p.asIdeal ≤ separationPrime hlc.isAB5Star ↔ (s : R) ∉ p.asIdeal
    exact ⟨fun h hp => ((mem_separationPrime_iff hlc.isAB5Star s).not.mpr s.property) (h hp),
      fun hp => hs ▸ chartPrime_le_of_not_mem hlc.isAB5Star s p hp⟩
  have hpre : φ ⁻¹' regularLocus R = regularLocus S := preimage_regularLocus
  have heq : regularLocus R = φ '' regularLocus S := by
    rw [← hpre, Set.image_preimage_eq_inter_range, range_localization_comap hlc.isAB5Star]
    exact (Set.inter_eq_left.mpr fun p hp => regular_le_separationPrime hlc.isAB5Star p hp).symm
  have hemb := PrimeSpectrum.localization_comap_isEmbedding S (deepDenominators R)
  have hOpen : IsOpen (Set.range φ) := hrange ▸ (PrimeSpectrum.basicOpen (s : R)).is_open'
  rw [heq]
  exact hemb.isInducing.isOpenMap hOpen _
    (isRegularLocusOpen_of_nonzero_conductor hlc (conductor_ne_bot_of_attained hlc.isAB5Star s hs))

/-- If the separation localization has nonzero conductor and is non-Noetherian, the closed
singular locus contracts to the singular locus of the original ring. -/
theorem isOpen_regularLocus_of_nonNoetherian (hlc : IsLinearlyCompact R R)
    (hC : conductor R ≠ ⊥) (hN : ¬ IsNoetherianRing (Localization (deepDenominators R))) :
    IsOpen (regularLocus R) := by
  let S := Localization (deepDenominators R)
  let f : R →+* S := algebraMap R S
  let φ := PrimeSpectrum.comap f
  have hT : deepDenominators R ≤ R⁰ := fun s hs =>
    mem_nonZeroDivisors_of_ne_zero (deep_nonzero ⟨s, hs⟩)
  let : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hT
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  let : IsLocalRing S := isLocalRing_of_isLinearlyCompact
    (isLinearlyCompact_localization hlc _ hT hd0 ((mem_conductor_iff d).mp hd) S)
  have hclosed : IsClosed ((regularLocus S)ᶜ) :=
    (isRegularLocusOpen_of_nonzero_conductor hlc hC).isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have hsing : IsLocalRing.closedPoint S ∉ regularLocus S := by
    intro hp
    let M := IsLocalRing.maximalIdeal S
    have : IsRegularLocalRing (Localization.AtPrime M) := hp
    let e := (IsLocalization.atUnits S M.primeCompl (S := Localization.AtPrime M)
      (fun x hx => IsLocalRing.notMem_maximalIdeal.mp hx)).toRingEquiv
    have : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv e.symm
    exact hN (inferInstance : IsNoetherianRing S)
  have hIP : I.comap f ≤ separationPrime hlc.isAB5Star := by
    have hIM : I ≤ IsLocalRing.maximalIdeal S := by
      have hh : IsLocalRing.closedPoint S ∈ (regularLocus S)ᶜ := hsing
      rwa [hI] at hh
    have hP : (φ (IsLocalRing.closedPoint S)).asIdeal ≤ separationPrime hlc.isAB5Star := by
      have hh : φ (IsLocalRing.closedPoint S) ∈ Set.range φ := Set.mem_range_self _
      rwa [range_localization_comap hlc.isAB5Star] at hh
    exact (Ideal.comap_mono (f := f) hIM).trans hP
  have heq : (regularLocus R)ᶜ = PrimeSpectrum.zeroLocus (I.comap f) := by
    ext p
    by_cases h : p.asIdeal ≤ separationPrime hlc.isAB5Star
    · have hp : p ∈ Set.range φ := by rwa [range_localization_comap hlc.isAB5Star]
      obtain ⟨q, rfl⟩ := hp
      have hreg : φ q ∈ regularLocus R ↔ q ∈ regularLocus S :=
        (Set.ext_iff.mp (preimage_regularLocus (R := R) (S := S)) q)
      change (φ q ∉ regularLocus R) ↔ I.comap f ≤ q.asIdeal.comap f
      rw [hreg]
      change q ∈ (regularLocus S)ᶜ ↔ _
      rw [hI]
      change I ≤ q.asIdeal ↔ _
      exact ⟨fun hq => Ideal.comap_mono (f := f) hq, fun hq => by
        rw [← IsLocalization.map_under (deepDenominators R) S I,
          ← IsLocalization.map_under (deepDenominators R) S q.asIdeal]
        exact Ideal.map_mono hq⟩
    · exact ⟨fun _ => hIP.trans (separationPrime_le_of_not_le hlc.isAB5Star p h),
        fun _ hp => h (regular_le_separationPrime hlc.isAB5Star p hp)⟩
  rw [← isClosed_compl_iff, heq]
  exact PrimeSpectrum.isClosed_zeroLocus _


/-- If multiplication by a deep element is injective on each quotient in a decreasing
filtration, it is eventually surjective on the successive layers. A failure at infinitely
many levels supplies an irredundant sequence after multiplying by successive quotients of
one common multiple of its powers. -/
theorem eventually_le_mul_sup (hlc : IsLinearlyCompact R R) (s : deepDenominators R)
    (F : ℕ → Ideal R) (hF : Antitone F) (hsat : ∀ n r, (s : R) * r ∈ F n → r ∈ F n) :
    ∃ N, ∀ n ≥ N, F n ≤ Ideal.span {(s : R)} * F n ⊔ F (n + 1) := by
  classical
  by_contra! h
  have pick (i : ℕ) : ∃ n ≥ i, ∃ y ∈ F n, y ∉ Ideal.span {(s : R)} * F n ⊔ F (n + 1) := by
    obtain ⟨n, hn, hn'⟩ := h i
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hn'
    exact ⟨n, hn, y, hy, hy'⟩
  choose len hlen y hy hnot using pick
  let index : ℕ → ℕ := Nat.rec 0 fun _ i => len i + 1
  let ns (n : ℕ) := len (index n)
  have hns (n : ℕ) : ns (n + 1) = len (ns n + 1) := rfl
  have hmono : StrictMono ns :=
    strictMono_nat_of_lt_succ fun n => hns n ▸ hlen (ns n + 1)
  let q (n : ℕ) := y (index n)
  have hq (n : ℕ) : q n ∈ F (ns n) := hy _
  have hqn (n : ℕ) : q n ∉ Ideal.span {(s : R)} * F (ns n) ⊔ F (ns n + 1) := hnot _
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.property
  choose z hz using fun n => Ideal.mem_span_singleton'.mp (mem_powInf.mp hd n)
  have hs0 : (s : R) ≠ 0 := deep_nonzero s
  have hzstep (n : ℕ) : z n = z (n + 1) * s := by
    apply mul_right_cancel₀ (pow_ne_zero n hs0)
    rw [hz n, mul_assoc, ← pow_succ', hz (n + 1)]
  have hzpow {i j : ℕ} (hij : i ≤ j) : z i = z j * (s : R) ^ (j - i) := by
    apply mul_right_cancel₀ (pow_ne_zero i hs0)
    rw [hz i, mul_assoc, ← pow_add, Nat.sub_add_cancel hij, hz j]
  have hsatpow (n k : ℕ) (r : R) (hr : (s : R) ^ k * r ∈ F n) : r ∈ F n := by
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      rw [pow_succ', mul_assoc] at hr
      exact ih (hsat n _ hr)
  let a (n : ℕ) := z (n + 1) * q n
  refine MaximalRing.not_antichain hlc a fun n hn => ?_
  obtain ⟨A, hA, hnA⟩ := Submodule.mem_span_finite_of_mem_span hn
  have hindex (r : A) : ∃ j, j ≠ n ∧ a j = r := hA r.property
  choose idx hi hnidx using hindex
  let m := max (n + 1) (A.attach.sup idx + 1)
  have hnm : n + 1 ≤ m := le_max_left _ _
  have hsplit : Ideal.span (A : Set R) ≤
      Ideal.span {z n} ⊔ Ideal.span {z m} * F (ns n + 1) := by
    refine Ideal.span_le.mpr fun r hr => ?_
    let j := idx ⟨r, hr⟩
    rw [← show a j = r from hnidx ⟨r, hr⟩]
    have hjm : j + 1 ≤ m :=
      (Nat.succ_le_succ (Finset.le_sup (f := idx) (Finset.mem_attach A ⟨r, hr⟩))).trans
        (le_max_right _ _)
    rcases lt_or_gt_of_ne (hi ⟨r, hr⟩) with hj | hj
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr
        ((MaximalRing.dvd_of_chain (ρ := fun _ => (s : R)) hzstep (show j + 1 ≤ n by omega)).trans
          (dvd_mul_right _ _)))
    · change a j ∈ _
      rw [show a j = z m * ((s : R) ^ (m - (j + 1)) * q j) by
        simp only [a]
        rw [← mul_assoc, ← hzpow hjm]]
      exact Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mul_mem_left _ _ (hF (hmono hj) (hq j))))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsplit hnA)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨w, hw, rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  have he : z (n + 1) * (q n - (s : R) * c) = z m * w := by
    rw [hzstep n] at huv
    simp only [a] at huv
    linear_combination -huv
  rw [hzpow hnm, mul_assoc] at he
  have hz0 : z m ≠ 0 := fun h => hd0 (by rw [← hz m, h, zero_mul])
  have hsmall : q n - (s : R) * c ∈ F (ns n + 1) := hsatpow _ _ _
    (mul_left_cancel₀ hz0 he ▸ hw)
  have hc : c ∈ F (ns n) := hsat _ _ (by
    simpa using (F (ns n)).sub_mem (hq n) (hF (Nat.le_succ _) hsmall))
  refine hqn n ?_
  have hsum : (s : R) * c + (q n - (s : R) * c) = q n := by ring
  exact hsum ▸ Submodule.add_mem_sup (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hc) hsmall

/-- If the filtration is separated, simultaneous congruences lift eventual division on all
successive layers to exact division on each sufficiently deep term. -/
theorem eventually_le_mul (hlc : IsLinearlyCompact R R) (s : deepDenominators R)
    (F : ℕ → Ideal R) (hF : Antitone F) (hsep : ⨅ n, F n = ⊥)
    (hsat : ∀ n r, (s : R) * r ∈ F n → r ∈ F n) :
    ∃ N, ∀ n ≥ N, F n ≤ Ideal.span {(s : R)} * F n := by
  classical
  obtain ⟨N, hN⟩ := eventually_le_mul_sup hlc s F hF hsat
  refine ⟨N, fun n hn y hy => ?_⟩
  have hlift (k : ℕ) : ∃ x ∈ F n, y - (s : R) * x ∈ F k := by
    induction k with
    | zero => exact ⟨0, zero_mem _, by simpa using hF (Nat.zero_le n) hy⟩
    | succ k ih =>
      by_cases hkn : n ≤ k
      · obtain ⟨x, hx, hr⟩ := ih
        obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp (hN k (hn.trans hkn) hr)
        obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
        refine ⟨x + z, add_mem hx (hF hkn hz), ?_⟩
        have hval : y - (s : R) * (x + z) = v := by linear_combination -he
        exact hval ▸ hv
      · exact ⟨0, zero_mem _, by simpa using hF (by omega : k + 1 ≤ n) hy⟩
  choose x hx hr using hlift
  obtain ⟨u, hu⟩ := hlc.of_directed (fun k => F n ⊓ F k) x (by
    intro i j
    refine ⟨max i j, ⟨⟨sub_mem (hx _) (hx _), ?_⟩, inf_le_inf_left _ (hF (le_max_left _ _))⟩,
      ⟨⟨sub_mem (hx _) (hx _), ?_⟩, inf_le_inf_left _ (hF (le_max_right _ _))⟩⟩
    · apply hsat i
      rw [show (s : R) * (x (max i j) - x i) =
        (y - (s : R) * x i) - (y - (s : R) * x (max i j)) by ring]
      exact sub_mem (hr i) (hF (le_max_left _ _) (hr _))
    · apply hsat j
      rw [show (s : R) * (x (max i j) - x j) =
        (y - (s : R) * x j) - (y - (s : R) * x (max i j)) by ring]
      exact sub_mem (hr j) (hF (le_max_right _ _) (hr _)))
  have hu₀ : u ∈ F n := by
    rw [← sub_add_cancel u (x 0)]
    exact add_mem (hu 0).1 (hx 0)
  have hzero : y - (s : R) * u = 0 := by
    apply Ideal.mem_bot.mp
    rw [← hsep]
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    rw [show y - (s : R) * u = (y - (s : R) * x k) - (s : R) * (u - x k) by ring]
    exact sub_mem (hr k) (Ideal.mul_mem_left _ _ (hu k).2)
  exact Ideal.mem_span_singleton_mul.mpr ⟨u, hu₀, (sub_eq_zero.mp hzero).symm⟩

end AtomicCompactDomain

end DartLean

end

-- (merged from DartLean/Slop/RingTheorems/T_102062/LeadingGrades.lean)

section

/-! # Leading grades of a subring of a discrete valuation ring

The filtration is the contraction of the powers of the maximal ideal.
Its graded maps send an element to its residue after division by the corresponding
power of a uniformizer. These are the coefficient modules in the separation
localization argument for atomic linearly compact domains. -/

namespace DartLean.AtomicCompactDomain

open IsLocalRing

section Grades

variable {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]
variable (R) (V) (π : V)

/-- The contraction of the (n)-th power of the uniformizer ideal. -/
def valuationLevel (n : ℕ) : Ideal R :=
  (Ideal.span {π ^ n}).comap (algebraMap R V)

variable {R V π}

theorem mem_valuationLevel_iff {n : ℕ} {x : R} :
    x ∈ valuationLevel R V π n ↔ ∃ z : V, π ^ n * z = algebraMap R V x := by
  change algebraMap R V x ∈ Ideal.span {π ^ n} ↔ _
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

theorem valuationLevel_antitone : Antitone (valuationLevel R V π) := by
  intro i j hij x hx
  obtain ⟨z, hz⟩ := mem_valuationLevel_iff.mp hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact mem_valuationLevel_iff.mpr ⟨π ^ k * z, by rw [← mul_assoc, ← pow_add, hz]⟩

theorem valuationLevel_zero : valuationLevel R V π 0 = ⊤ := by
  simp [valuationLevel]

theorem valuationLevel_one [IsLocalRing V] (hπ : maximalIdeal V = Ideal.span {π}) :
    valuationLevel R V π 1 = (maximalIdeal V).comap (algebraMap R V) := by
  simp [valuationLevel, hπ]

theorem mul_mem_valuationLevel {i j : ℕ} {x y : R}
    (hx : x ∈ valuationLevel R V π i) (hy : y ∈ valuationLevel R V π j) :
    x * y ∈ valuationLevel R V π (i + j) := by
  obtain ⟨a, ha⟩ := mem_valuationLevel_iff.mp hx
  obtain ⟨b, hb⟩ := mem_valuationLevel_iff.mp hy
  exact mem_valuationLevel_iff.mpr ⟨a * b, by rw [map_mul, ← ha, ← hb, pow_add]; ring⟩

variable [IsDomain V]

/-- Two powers of a nonunit with unit cofactors cannot represent the same
nonzero element at different exponents. -/
private theorem not_dvd_pow_succ_mul_unit (hπ : Irreducible π) (n : ℕ) {u : V}
    (hu : IsUnit u) : ¬π ^ (n + 1) ∣ π ^ n * u := by
  rintro ⟨z, hz⟩
  rw [pow_succ, mul_assoc] at hz
  have he : u = π * z := mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) hz
  exact hπ.not_isUnit (isUnit_of_dvd_unit ⟨z, he⟩ hu)

/-- The DVR filtration is separated on any subring. -/
theorem valuationLevel_separated [IsDiscreteValuationRing V]
    (hπ : Irreducible π) (hinj : Function.Injective (algebraMap R V)) :
    ⨅ n, valuationLevel R V π n = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Ideal.mem_bot]
  by_contra hn
  have hmap := (map_ne_zero_iff _ hinj).mpr hn
  obtain ⟨n, ha⟩ := IsDiscreteValuationRing.associated_pow_irreducible hmap hπ
  obtain ⟨u, hu⟩ := ha.symm
  have hv := (Submodule.mem_iInf _).mp hx (n + 1)
  have hdiv : π ^ (n + 1) ∣ algebraMap R V x :=
    Ideal.mem_span_singleton.mp hv
  rw [← hu] at hdiv
  exact not_dvd_pow_succ_mul_unit hπ n u.isUnit hdiv

omit [IsDomain V] in
/-- An invertible coefficient in the DVR can be cancelled in every level. -/
theorem mul_mem_valuationLevel_iff {s x : R} {n : ℕ} (hs : IsUnit (algebraMap R V s)) :
    s * x ∈ valuationLevel R V π n ↔ x ∈ valuationLevel R V π n := by
  refine ⟨fun hx => ?_, fun hx => (valuationLevel R V π n).mul_mem_left s hx⟩
  obtain ⟨u, hsu⟩ := hs
  obtain ⟨z, hz⟩ := mem_valuationLevel_iff.mp hx
  refine mem_valuationLevel_iff.mpr ⟨z * ↑u⁻¹, ?_⟩
  rw [← mul_assoc, hz, map_mul, ← hsu, mul_right_comm, Units.mul_inv, one_mul]

variable [IsDiscreteValuationRing V]

/-- Divide by the uniformizer power in the filtered module and reduce to the residue field. -/
noncomputable def gradeMap (hπ : π ≠ 0) (n : ℕ) :
    valuationLevel R V π n →ₗ[R] ResidueField V :=
  let f : V →ₗ[R] V := π ^ n • LinearMap.id
  let hf : Function.Injective f := fun x y h =>
    mul_left_cancel₀ (pow_ne_zero n hπ) h
  let g : valuationLevel R V π n →ₗ[R] V :=
    (Algebra.linearMap R V).comp (valuationLevel R V π n).subtype
  ((Algebra.linearMap V (ResidueField V)).restrictScalars R).comp <|
    (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp <|
      g.codRestrict (LinearMap.range f) fun x => by
        obtain ⟨z, hz⟩ := mem_valuationLevel_iff.mp x.property
        exact ⟨z, hz⟩

theorem gradeMap_eq_of_mul (hπ : π ≠ 0) {n : ℕ} (x : valuationLevel R V π n)
    {z : V} (hz : π ^ n * z = algebraMap R V x) :
    gradeMap hπ n x = residue V z := by
  let f : V →ₗ[R] V := π ^ n • LinearMap.id
  let hf : Function.Injective f := fun a b h =>
    mul_left_cancel₀ (pow_ne_zero n hπ) h
  change residue V ((LinearEquiv.ofInjective f hf).symm
    ⟨algebraMap R V x, _⟩) = residue V z
  congr 1
  apply (LinearEquiv.ofInjective f hf).injective
  simp only [LinearEquiv.apply_symm_apply]
  exact Subtype.ext hz.symm

theorem gradeMap_mul (hπ : π ≠ 0) {i j : ℕ} (x : valuationLevel R V π i)
    (y : valuationLevel R V π j) :
    gradeMap hπ (i + j) ⟨(x : R) * y, mul_mem_valuationLevel x.property y.property⟩ =
      gradeMap hπ i x * gradeMap hπ j y := by
  obtain ⟨a, ha⟩ := mem_valuationLevel_iff.mp x.property
  obtain ⟨b, hb⟩ := mem_valuationLevel_iff.mp y.property
  rw [gradeMap_eq_of_mul hπ x ha, gradeMap_eq_of_mul hπ y hb,
    gradeMap_eq_of_mul hπ _ (z := a * b), map_mul]
  change π ^ (i + j) * (a * b) = algebraMap R V ((x : R) * y)
  rw [pow_add, map_mul, ← ha, ← hb]
  ring

theorem gradeMap_eq_zero_iff (hπ : Irreducible π) {n : ℕ}
    (x : valuationLevel R V π n) :
    gradeMap hπ.ne_zero n x = 0 ↔ (x : R) ∈ valuationLevel R V π (n + 1) := by
  obtain ⟨z, hz⟩ := mem_valuationLevel_iff.mp x.property
  rw [gradeMap_eq_of_mul hπ.ne_zero x hz, residue_eq_zero_iff]
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton, mem_valuationLevel_iff]
  refine ⟨fun ⟨w, hw⟩ => ⟨w, by rw [pow_succ, mul_assoc, ← hw, hz]⟩, ?_⟩
  rintro ⟨w, hw⟩
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero) ?_⟩
  rw [← mul_assoc, ← pow_succ, hz, hw]

/-- Every nonzero element has an exact grade and a nonzero leading coefficient. -/
theorem exists_gradeMap_ne_zero (hπ : Irreducible π)
    {x : R} (hx : algebraMap R V x ≠ 0) :
    ∃ (n : ℕ) (hm : x ∈ valuationLevel R V π n), gradeMap hπ.ne_zero n ⟨x, hm⟩ ≠ 0 := by
  obtain ⟨n, ha⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hπ
  obtain ⟨u, hu⟩ := ha.symm
  refine ⟨n, mem_valuationLevel_iff.mpr ⟨u, hu⟩, ?_⟩
  rw [gradeMap_eq_of_mul hπ.ne_zero _ hu]
  exact (u.isUnit.map (residue V)).ne_zero

/-- The order of a nonzero element at the given DVR, extended by zero at zero. -/
noncomputable def leadOrder (hπ : Irreducible π) (x : R) : ℕ :=
  open Classical in
  if hx : algebraMap R V x = 0 then 0 else (exists_gradeMap_ne_zero hπ hx).choose

theorem mem_leadOrder (hπ : Irreducible π) (x : R) :
    x ∈ valuationLevel R V π (leadOrder hπ x) := by
  classical
  by_cases hx : algebraMap R V x = 0
  · rw [leadOrder, dite_eq_left hx, valuationLevel_zero]
    trivial
  · rw [leadOrder, dite_eq_right hx]
    exact (exists_gradeMap_ne_zero hπ hx).choose_spec.choose

/-- The residue after dividing by the exact power of the uniformizer. -/
noncomputable def lead (hπ : Irreducible π) (x : R) : ResidueField V :=
  gradeMap hπ.ne_zero _ ⟨x, mem_leadOrder hπ x⟩

theorem lead_eq_gradeMap_of_order_eq (hπ : Irreducible π) {x : R} {n : ℕ}
    (hn : leadOrder hπ x = n) (hx : x ∈ valuationLevel R V π n) :
    lead hπ x = gradeMap hπ.ne_zero n ⟨x, hx⟩ :=
  Eq.recOn (motive := fun i _ => ∀ h : x ∈ valuationLevel R V π i,
    lead hπ x = gradeMap hπ.ne_zero i ⟨x, h⟩) hn (fun _ => rfl) hx

theorem lead_ne_zero (hπ : Irreducible π) {x : R} (hx : algebraMap R V x ≠ 0) :
    lead hπ x ≠ 0 := by
  classical
  have hh := exists_gradeMap_ne_zero hπ hx
  have he : leadOrder hπ x = hh.choose := by simp [leadOrder, hx]
  rw [lead_eq_gradeMap_of_order_eq hπ he hh.choose_spec.choose]
  exact hh.choose_spec.choose_spec

theorem not_mem_leadOrder_succ (hπ : Irreducible π) {x : R}
    (hx : algebraMap R V x ≠ 0) : x ∉ valuationLevel R V π (leadOrder hπ x + 1) := by
  intro hm
  let a := (⟨x, mem_leadOrder hπ x⟩ : valuationLevel R V π (leadOrder hπ x))
  exact lead_ne_zero hπ hx ((gradeMap_eq_zero_iff hπ a).mpr hm)

theorem leadOrder_eq_of_gradeMap_ne_zero (hπ : Irreducible π) {n : ℕ}
    (x : valuationLevel R V π n) (hx : gradeMap hπ.ne_zero n x ≠ 0)
    (hx0 : algebraMap R V (x : R) ≠ 0) : leadOrder hπ (x : R) = n := by
  have hn := (gradeMap_eq_zero_iff hπ x).not.mp hx
  rcases lt_trichotomy (leadOrder hπ (x : R)) n with h | h | h
  · exact (not_mem_leadOrder_succ hπ hx0
      (valuationLevel_antitone (Nat.succ_le_of_lt h) x.property)).elim
  · exact h
  · exact (hn (valuationLevel_antitone (Nat.succ_le_of_lt h) (mem_leadOrder hπ (x : R)))).elim

theorem mem_valuationLevel_iff_le (hπ : Irreducible π) {x : R}
    (hx : algebraMap R V x ≠ 0) (n : ℕ) :
    x ∈ valuationLevel R V π n ↔ n ≤ leadOrder hπ x := by
  refine ⟨fun hm => ?_, fun h => valuationLevel_antitone h (mem_leadOrder hπ x)⟩
  by_contra! h
  exact not_mem_leadOrder_succ hπ hx (valuationLevel_antitone (Nat.succ_le_of_lt h) hm)

theorem leadOrder_mul (hπ : Irreducible π) {x y : R}
    (hx : algebraMap R V x ≠ 0) (hy : algebraMap R V y ≠ 0) :
    leadOrder hπ (x * y) = leadOrder hπ x + leadOrder hπ y := by
  let a := (⟨x, mem_leadOrder hπ x⟩ : valuationLevel R V π (leadOrder hπ x))
  let b := (⟨y, mem_leadOrder hπ y⟩ : valuationLevel R V π (leadOrder hπ y))
  have hxy : algebraMap R V (x * y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx hy
  have hc := gradeMap_mul hπ.ne_zero a b
  refine leadOrder_eq_of_gradeMap_ne_zero hπ
    ⟨x * y, mul_mem_valuationLevel a.property b.property⟩ ?_ hxy
  change gradeMap hπ.ne_zero _ ⟨(a : R) * (b : R), _⟩ ≠ 0
  rw [hc]
  exact mul_ne_zero (lead_ne_zero hπ hx) (lead_ne_zero hπ hy)

theorem lead_mul (hπ : Irreducible π) {x y : R}
    (hx : algebraMap R V x ≠ 0) (hy : algebraMap R V y ≠ 0) :
    lead hπ (x * y) = lead hπ x * lead hπ y := by
  let a := (⟨x, mem_leadOrder hπ x⟩ : valuationLevel R V π (leadOrder hπ x))
  let b := (⟨y, mem_leadOrder hπ y⟩ : valuationLevel R V π (leadOrder hπ y))
  rw [lead_eq_gradeMap_of_order_eq hπ (leadOrder_mul hπ hx hy)
    (mul_mem_valuationLevel a.property b.property)]
  exact gradeMap_mul hπ.ne_zero a b

theorem lead_eq_algebraMap_of_order_zero (hπ : Irreducible π) {x : R}
    (hx : leadOrder hπ x = 0) : lead hπ x = algebraMap R (ResidueField V) x := by
  have h0 : x ∈ valuationLevel R V π 0 := by rw [valuationLevel_zero]; trivial
  rw [lead_eq_gradeMap_of_order_eq hπ hx h0]
  exact gradeMap_eq_of_mul hπ.ne_zero _ (z := algebraMap R V x) (by simp)

end Grades

end DartLean.AtomicCompactDomain

end

-- (merged from DartLean/Slop/RingTheorems/T_102062/Goldman.lean)

section

/-! # A finite type coefficient algebra containing a fraction field

If a finitely generated domain over (D) contains (operatorname{Frac}(D)), its
closed point over the fraction field gives a field finite over (operatorname{Frac}(D)).
Clearing denominators of the images of the generators makes this field integral
over (D[1/d]), forcing (D[1/d]) to be a field. In the separation localization
argument this replaces comparison of valuations on the leading coefficients. -/

namespace DartLean.AtomicCompactDomain

section Field

variable {D K L : Type*} [CommRing D] [IsDomain D] [Field K] [Field L]
  [Algebra D K] [IsFractionRing D K] [Algebra D L] [Algebra K L] [IsScalarTower D K L]

/-- A field finite type over a domain and integral over its fraction field forces
some principal localization of the domain to be a field. -/
theorem exists_isField_away_of_integral [Algebra.FiniteType D L]
    [Algebra.IsIntegral K L] :
    ∃ d : D, d ≠ 0 ∧ IsField (Localization.Away d) := by
  classical
  obtain ⟨S, hS⟩ := ‹Algebra.FiniteType D L›.out
  choose t ht using fun x : L =>
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors D)
      x (Algebra.IsIntegral.isIntegral (R := K) x)
  let d : D := ∏ x ∈ S, (t x : D)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ =>
    nonZeroDivisors.ne_zero (t x).property
  have hdK : algebraMap D K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hd
  let A := Localization.Away d
  let : Algebra A K := (IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hdK)).toAlgebra
  let : IsScalarTower D A K := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq _ _ _).symm
  let : Algebra A L := Algebra.compHom L ((algebraMap K L).comp (algebraMap A K))
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower D A L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap D L r = algebraMap K L (algebraMap A K (algebraMap D A r))
    rw [← IsScalarTower.algebraMap_apply D A K,
      ← IsScalarTower.algebraMap_apply D K L]
  have hunit : IsUnit (algebraMap D A d) := IsLocalization.Away.algebraMap_isUnit d
  have hgen : ∀ x ∈ S, IsIntegral A x := by
    intro x hx
    have hu : IsUnit (algebraMap D A (t x : D)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun y : L => (t y : D)) hx)) hunit
    obtain ⟨u, hu⟩ := hu
    have htx : IsIntegral A ((t x : D) • x) := (ht x).tower_top
    have e : x = (algebraMap A L (↑(u⁻¹ : Aˣ) : A)) * ((t x : D) • x) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply D A L, ← hu, ← mul_assoc, ← map_mul,
        Units.inv_mul, map_one, one_mul]
    exact e ▸ (isIntegral_algebraMap (x := (↑(u⁻¹ : Aˣ) : A))).mul htx
  have hTop : Algebra.adjoin A (S : Set L) = ⊤ := by
    apply top_le_iff.mp
    intro x _
    have hle : Algebra.adjoin D (S : Set L) ≤ (Algebra.adjoin A (S : Set L)).restrictScalars D :=
      Algebra.adjoin_le fun _ hx => Algebra.subset_adjoin hx
    apply hle
    rw [hS]
    trivial
  have hh : Algebra.adjoin A (S : Set L) ≤ integralClosure A L :=
    Algebra.adjoin_le hgen
  have : Algebra.IsIntegral A L := ⟨fun x => hh (by rw [hTop]; trivial)⟩
  have hinj : Function.Injective (algebraMap A K) := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)]
    intro x y
    rw [← IsScalarTower.algebraMap_apply D A K, ← IsScalarTower.algebraMap_apply D A K]
    exact ⟨fun h => congrArg (algebraMap D K) ((IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hd))) h),
      fun h => congrArg (algebraMap D A) (IsFractionRing.injective D K h)⟩
  have hiL : Function.Injective (algebraMap A L) :=
    (algebraMap K L).injective.comp hinj
  exact ⟨d, hd, isField_of_isIntegral_of_isField hiL (Field.toIsField L)⟩

end Field

section Algebra

variable {D K F : Type*} [CommRing D] [IsDomain D] [Field K] [Field F]
  [Algebra D K] [IsFractionRing D K] [Algebra D F] [Algebra K F] [IsScalarTower D K F]

/-- Finite type domain algebras can contain the fraction field only in the Goldman case. -/
theorem exists_isField_away_of_fractionRing_subset (E : Subalgebra D F) (hE : E.FG)
    (hK : ∀ x : K, algebraMap K F x ∈ E) :
    ∃ d : D, d ≠ 0 ∧ IsField (Localization.Away d) := by
  let : Algebra K E := ((algebraMap K F).codRestrict E.toSubring hK).toAlgebra
  let : IsScalarTower D K E := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply D K F x)
  let : Algebra.FiniteType D E := (Subalgebra.fg_iff_finiteType E).mp hE
  let : Algebra.FiniteType K E := Algebra.FiniteType.of_restrictScalars_finiteType D K E
  obtain ⟨m, hm⟩ := Ideal.exists_maximal E
  let : m.IsMaximal := hm
  let L := E ⧸ m
  let : Field L := Ideal.Quotient.field m
  let : Algebra.FiniteType D L := inferInstance
  let : Algebra.FiniteType K L := inferInstance
  let : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  have : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  exact exists_isField_away_of_integral (D := D) (K := K) (L := L)

end Algebra

section Separation

variable {R : Type*} [CommRing R] [IsDomain R]

/-- At nonattainment, every principal chart still has a nonzero prime over the
separation prime. Thus the separation quotient has no Goldman element. -/
theorem not_isField_away_separationQuotient (hab : IsAB5Star R R)
    (hatt : ¬∃ s : deepDenominators R, chartPrime hab s = separationPrime hab)
    (d : R ⧸ separationPrime hab) (hd : d ≠ 0) : ¬ IsField (Localization.Away d) := by
  let P := separationPrime hab
  let : P.IsPrime := separationPrime_isPrime hab
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
  have hs : s ∉ P := fun hs => hd (Ideal.Quotient.eq_zero_iff_mem.mpr hs)
  let t : deepDenominators R := ⟨s, (mem_separationPrime_iff hab s).not.mp hs⟩
  let Q := chartPrime hab t
  have hQP : P ≤ Q := iInf_le _ t
  have hlt : P < Q := lt_of_le_of_ne hQP fun h => hatt ⟨t, h.symm⟩
  obtain ⟨x, hxQ, hxP⟩ := Set.not_subset.mp hlt.not_ge
  have hx0 : Ideal.Quotient.mk P x ≠ 0 := fun h =>
    hxP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let A := Localization.Away (Ideal.Quotient.mk P s)
  have hinj : Function.Injective (algebraMap (R ⧸ P) A) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hd))
  intro hA
  have hu : IsUnit (algebraMap (R ⧸ P) A (Ideal.Quotient.mk P x)) :=
    by
      obtain ⟨y, hy⟩ := hA.mul_inv_cancel ((map_ne_zero_iff _ hinj).mpr hx0)
      exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := A) (Ideal.Quotient.mk P s)).mp hu
  obtain ⟨y, hy⟩ := hn
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : s ^ n - x * r ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_pow, map_mul, hy, sub_self]
  have hq : Q.IsPrime := chartPrime_isPrime hab t
  have hsn : s ^ n ∈ Q := by
    have := Q.add_mem (hQP he) (Q.mul_mem_right r hxQ)
    simpa using this
  have hsQ : s ∈ Q := hq.mem_of_pow_mem n hsn
  exact ((not_mem_chartPrime_iff hab t s).mpr ⟨1, by simp [t]⟩) hsQ

end Separation

end DartLean.AtomicCompactDomain

end

-- (merged from DartLean/Slop/RingTheorems/T_102062/CoefficientModules.lean)

section

/-! # Divisibility and finite spans in compact coefficient modules

A class divisible by every deep denominator can be lifted simultaneously to a
multiple of every such denominator. When no such nonzero class exists, the
intersection of the scaled coefficient modules is zero, so directed finite
containment gives one of these modules inside a finite span. -/

namespace DartLean.AtomicCompactDomain

open IsLocalRing

section Lift

variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Every simultaneously divisible coefficient lifts to the conductor. -/
theorem exists_conductor_lift (hlc : IsLinearlyCompact R R) (I : Ideal R)
    (f : I →ₗ[R] M) (z : M)
    (hz : ∀ s : deepDenominators R, ∃ y : I, f ((s : R) • y) = z) :
    ∃ x : I, (x : R) ∈ conductor R ∧ f x = z := by
  classical
  choose y hy using hz
  let c (s : deepDenominators R) : I := (s : R) • y s
  let A (s : deepDenominators R) : Submodule R I :=
    LinearMap.range ((s : R) • (LinearMap.id : I →ₗ[R] I))
  let N (s : deepDenominators R) := LinearMap.ker f ⊓ A s
  have hc : ∀ s, c s ∈ A s := fun s => ⟨y s, rfl⟩
  have ha (s t : deepDenominators R) (hst : (s : R) ∣ (t : R)) : A t ≤ A s := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := hst
    exact ⟨a • x, by change (s : R) • (a • x) = (t : R) • x; rw [← mul_smul, ha]⟩
  obtain ⟨x, hx⟩ := (hlc.of_le I).of_directed N c fun i j => by
    have hi := ha i (i * j) (dvd_mul_right _ _)
    have hj := ha j (i * j) (dvd_mul_left _ _)
    refine ⟨i * j, ⟨⟨?_, sub_mem (hi (hc _)) (hc _)⟩, inf_le_inf_left _ hi⟩,
      ⟨⟨?_, sub_mem (hj (hc _)) (hc _)⟩, inf_le_inf_left _ hj⟩⟩
    all_goals
      apply LinearMap.mem_ker.mpr
      simp only [map_sub, c, hy, sub_self]
  refine ⟨x, (mem_conductor_iff _).mpr fun s => ?_, ?_⟩
  · have hm : x ∈ A s := (sub_add_cancel x (c s)) ▸ add_mem (hx s).2 (hc s)
    obtain ⟨q, hq⟩ := hm
    exact ⟨q, congrArg Subtype.val hq.symm⟩
  · have h := (LinearMap.mem_ker.mp (hx 1).1)
    rw [map_sub, hy] at h
    exact sub_eq_zero.mp h

end Lift

section Finite

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Directed finite containment with the intersection retained as an error ideal. -/
theorem exists_fg_inf_le_sup (hab : IsAB5Star R R) {ι : Type*} [Nonempty ι]
    (F : ι → Ideal R) (hF : Directed (· ≥ ·) F) (J : Ideal R) :
    ∃ i, ∃ J₀ : Ideal R, J₀.FG ∧ J₀ ≤ J ∧ J ⊓ F i ≤ J₀ ⊔ ⨅ k, F k := by
  classical
  by_contra! h
  have pick (i : ι) (s : Finset R) (hs : (s : Set R) ⊆ J) :
      ∃ (y : R) (k : ι), y ∈ J ⊓ F i ∧ F k ≤ F i ∧ y ∉ Ideal.span (s : Set R) ⊔ F k := by
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp
      (h i (Ideal.span (s : Set R)) ⟨s, rfl⟩ (Ideal.span_le.mpr hs))
    have hex : ∃ k, y ∉ Ideal.span (s : Set R) ⊔ F k := by
      by_contra! ha
      apply hy'
      have hh := hab (Ideal.span (s : Set R)) (Set.range F) (directedOn_range.mpr hF)
      rw [iInf_range, sInf_range] at hh
      exact hh ((Submodule.mem_iInf _).mpr ha)
    obtain ⟨k, hk⟩ := hex
    obtain ⟨l, hli, hlk⟩ := hF i k
    exact ⟨y, l, hy, hli, fun hey => hk (sup_le_sup_left hlk _ hey)⟩
  choose g k hg hk hnot using pick
  let seq : ℕ → ι × {s : Finset R // (s : Set R) ⊆ J} :=
    Nat.rec (Classical.choice ‹Nonempty ι›, ⟨∅, by simp⟩)
      (fun _ q => (k q.1 q.2.val q.2.property,
        ⟨insert (g q.1 q.2.val q.2.property) q.2.val, by
          rw [Finset.coe_insert]
          exact Set.insert_subset (hg _ _ q.2.property).1 q.2.property⟩))
  let y (n : ℕ) := g (seq n).1 (seq n).2.val (seq n).2.property
  have hseq (n : ℕ) : ((seq n).2.val : Set R) = y '' Set.Iio n := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change ((insert (y n) (seq n).2.val : Finset R) : Set R) = _
      rw [Finset.coe_insert, ih]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact Or.inr ⟨i, hlt, rfl⟩
        · exact Or.inl rfl
  have hm : Antitone fun n => F (seq n).1 :=
    antitone_nat_of_succ_le fun n => hk _ _ (seq n).2.property
  refine AB5Ring.not_antichain hab y fun n hn => hnot (seq n).1 _ (seq n).2.property ?_
  refine (Ideal.span_le.mpr ?_) hn
  rintro _ ⟨m, hm', rfl⟩
  rcases lt_or_gt_of_ne hm' with hlt | hgt
  · exact Ideal.mem_sup_left (Ideal.subset_span ((hseq n).symm ▸ ⟨m, hlt, rfl⟩))
  · exact Ideal.mem_sup_right (hm (Nat.succ_le_of_lt hgt) (hg (seq m).1 _ (seq m).2.property).2)

end Finite

section Grades

variable {R V : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V]
  {π : V} (hπ : Irreducible π)

/-- If the conductor has zero image in a grade, some scalar multiple of the
coefficient module is contained in a finite span. -/
theorem exists_fg_gradeMap_smul_le (hlc : IsLinearlyCompact R R)
    {n : ℕ} (hC : conductor R ≤ valuationLevel R V π (n + 1)) :
    ∃ (s : deepDenominators R) (G : Submodule R (ResidueField V)), G.FG ∧
      ∀ x : valuationLevel R V π n, gradeMap hπ.ne_zero n ((s : R) • x) ∈ G := by
  let I := valuationLevel R V π n
  let I' := valuationLevel R V π (n + 1)
  let f := gradeMap (R := R) hπ.ne_zero n
  let F (s : deepDenominators R) : Ideal R := Ideal.span {(s : R)} * I ⊔ I'
  have hI : I' ≤ I := valuationLevel_antitone (Nat.le_succ n)
  have hF (s : deepDenominators R) : F s ≤ I := sup_le Ideal.mul_le_right hI
  have hmono (s t : deepDenominators R) (hst : (s : R) ∣ (t : R)) : F t ≤ F s :=
    sup_le_sup_right (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.mpr hst)) _
  have hsep : ⨅ s, F s = I' := by
    refine le_antisymm ?_ (le_iInf fun _ => le_sup_right)
    intro x hx
    have hsub : x ∈ I := hF 1 ((Submodule.mem_iInf _).mp hx 1)
    let w : I := ⟨x, hsub⟩
    have hdiv : ∀ s : deepDenominators R, ∃ y : I, f ((s : R) • y) = f w := by
      intro s
      obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx s)
      obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
      refine ⟨⟨y, hy⟩, ?_⟩
      have hv0 : f (⟨v, hI hv⟩ : I) = 0 := (gradeMap_eq_zero_iff hπ _).mpr hv
      have hsum : (s : R) • (⟨y, hy⟩ : I) + ⟨v, hI hv⟩ = w := Subtype.ext he
      rw [← hsum, map_add, hv0, add_zero]
    obtain ⟨y, hy, hfy⟩ := exists_conductor_lift hlc I f (f w) hdiv
    exact (gradeMap_eq_zero_iff hπ w).mp (hfy.symm.trans ((gradeMap_eq_zero_iff hπ y).mpr (hC hy)))
  obtain ⟨s, J, hJ, hJI, hcut⟩ :=
    exists_fg_inf_le_sup hlc.isAB5Star F (fun a b =>
      ⟨a * b, hmono a _ (dvd_mul_right _ _), hmono b _ (dvd_mul_left _ _)⟩) I
  let f' := f.comp (Submodule.inclusion hJI)
  let G := LinearMap.range f'
  let : Module.Finite R J := Module.Finite.iff_fg.mpr hJ
  have hFG : G.FG := Submodule.fg_range f'
  refine ⟨s, G, hFG, fun x => ?_⟩
  have hmem : (s : R) * (x : R) ∈ J ⊔ I' := by
    rw [← hsep]
    apply hcut
    exact ⟨I.mul_mem_left _ x.property,
      Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) x.property)⟩
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hmem
  refine ⟨⟨a, ha⟩, ?_⟩
  change f ⟨a, hJI ha⟩ = f ((s : R) • x)
  have hsum : (⟨a, hJI ha⟩ : I) + ⟨b, hI hb⟩ = (s : R) • x := Subtype.ext he
  have hb0 : f (⟨b, hI hb⟩ : I) = 0 := (gradeMap_eq_zero_iff hπ _).mpr hb
  rw [← hsum, map_add, hb0, add_zero]

end Grades

end DartLean.AtomicCompactDomain

end

-- (merged from DartLean/Slop/RingTheorems/T_102062/BoundedCoefficients.lean)

section

/-! # Finitely generated algebras for bounded leading grades

A finite range of positive grades with zero conductor image has coefficients in
one finitely generated algebra over the separation quotient. The algebra is
obtained by adjoining the finite spans and the inverses of their scalar
denominators. Degree zero already lies in the image of the separation quotient. -/

namespace DartLean.AtomicCompactDomain

open IsLocalRing

section Grades

variable {R D V : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [CommRing D] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V]
  [Algebra R D] [Algebra D (ResidueField V)] [IsScalarTower R D (ResidueField V)]
  {π : V} (hπ : Irreducible π)

/-- One finite-type algebra contains the coefficients of a bounded range of
grades on which the conductor has zero image. A prescribed coefficient can
be made invertible in this algebra by adjoining its inverse. -/
theorem exists_fg_algebra_of_bounded_grades
    (hlc : IsLinearlyCompact R R)
    (hs : ∀ s : deepDenominators R, algebraMap R (ResidueField V) (s : R) ≠ 0)
    {b : ℕ} (hC : ∀ n : ℕ, 0 < n → n ≤ b → conductor R ≤ valuationLevel R V π (n + 1))
    (z : ResidueField V) :
    ∃ E : Subalgebra D (ResidueField V), E.FG ∧ z⁻¹ ∈ E ∧
      ∀ x : R, leadOrder hπ x ≤ b → lead hπ x ∈ E := by
  classical
  let F := ResidueField V
  let I := {n : ℕ // n ∈ Finset.Icc 1 b}
  let : Fintype I := Finset.Subtype.fintype (Finset.Icc 1 b)
  have hI (i : I) := Finset.mem_Icc.mp i.property
  choose s G hG hbound using fun n : I =>
    exists_fg_gradeMap_smul_le hπ hlc (hC n (hI n).1 (hI n).2)
  choose g hg using hG
  let T : Finset F := insert z⁻¹ (Finset.univ.biUnion fun i : I =>
    insert ((algebraMap R F (s i : R))⁻¹) (g i))
  refine ⟨Algebra.adjoin D (T : Set F), ⟨T, rfl⟩, Algebra.subset_adjoin (by simp [T]), ?_⟩
  let E := Algebra.adjoin D (T : Set F)
  intro x hx
  by_cases h0 : leadOrder hπ x = 0
  · rw [lead_eq_algebraMap_of_order_zero hπ h0, IsScalarTower.algebraMap_apply R D F]
    exact E.algebraMap_mem _
  let n : I := ⟨leadOrder hπ x, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hx⟩⟩
  have hGle : G n ≤ E.toSubmodule.restrictScalars R := by
    rw [← hg n]
    apply Submodule.span_le.mpr
    intro y hy
    exact Algebra.subset_adjoin (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ _, Finset.mem_insert_of_mem hy⟩))
  have hm : (algebraMap R F (s n : R)) * lead hπ x ∈ E := by
    have hh := hGle (hbound n (⟨x, mem_leadOrder hπ x⟩ : valuationLevel R V π (n : ℕ)))
    rw [map_smul, Algebra.smul_def] at hh
    exact hh
  have hi : (algebraMap R F (s n : R))⁻¹ ∈ E :=
    Algebra.subset_adjoin (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨n, Finset.mem_univ _, Finset.mem_insert_self _ _⟩))
  have hh := E.mul_mem hi hm
  have he : (algebraMap R F (s n : R))⁻¹ * algebraMap R F (s n : R) = 1 :=
    inv_mul_cancel₀ (hs (s n))
  rw [← mul_assoc, he, one_mul] at hh
  exact hh

end Grades

end DartLean.AtomicCompactDomain

end

-- (merged from DartLean/Slop/RingTheorems/T_102062/DominatingDVR.lean)

section

/-! # A discrete valuation centred on a Noetherian local domain

A blow-up chart makes the maximal ideal principal. Localizing at a prime minimal
over its generator yields a one-dimensional domain. The Krull–Akizuki theorem
applies to this localization's normalization without any finiteness hypothesis
on normalization of the original ring. This proves the existence statement in
Stacks Project, Tag 00P7. -/

namespace DartLean.AtomicCompactDomain

open IsLocalRing

universe u

variable {B K : Type u} [CommRing B] [IsDomain B] [Field K]
  [Algebra B K] [IsFractionRing B K]

omit [IsDomain B] [IsFractionRing B K] in
private theorem exists_dvr_dominating_dimensionLEOne
    {L : Type u} [CommRing L] [IsDomain L] [IsLocalRing L] [IsNoetherianRing L]
    [Ring.DimensionLEOne L] [Algebra B L] [Algebra L K] [IsScalarTower B L K]
    [IsFractionRing L K] [IsLocalRing B] [IsLocalHom (algebraMap B L)]
    {z : L} (hz : z ≠ 0) (hzm : z ∈ maximalIdeal L) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : Algebra B V) (_ : Algebra V K)
      (_ : IsScalarTower B V K), IsFractionRing V K ∧ IsDiscreteValuationRing V ∧
        ∃ _ : IsLocalRing V, IsLocalHom (algebraMap B V) := by
  let N := integralClosure L K
  let : IsDedekindDomain N := TauCeti.integralClosure.isDedekindDomain L K K
  have hiN : Function.Injective (algebraMap L N) := fun x y h =>
    (IsFractionRing.injective L K) (congrArg Subtype.val h)
  obtain ⟨Q, hQ, hQL⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := N) (maximalIdeal L) (by
    intro x hx
    have he : x = 0 := (map_eq_zero_iff _ hiN).mp hx
    rw [he]; exact zero_mem _)
  let : Q.IsPrime := hQ
  let V := Localization.AtPrime Q
  let : Algebra B N := Algebra.compHom N ((algebraMap L N).comp (algebraMap B L))
  let : IsFractionRing N K :=
    IsIntegralClosure.isFractionRing_of_finite_extension L K K N
  let : Algebra V K := IsLocalization.localizationAlgebraOfSubmonoidLe V K Q.primeCompl
    (nonZeroDivisors N) Q.primeCompl_le_nonZeroDivisors
  let : IsScalarTower N V K := IsLocalization.localization_isScalarTower_of_submonoid_le V K
    Q.primeCompl (nonZeroDivisors N) Q.primeCompl_le_nonZeroDivisors
  let : IsScalarTower B V K := IsScalarTower.of_algebraMap_eq fun b => by
    rw [IsScalarTower.algebraMap_apply B N V]
    change algebraMap B K b = algebraMap V K (algebraMap N V (algebraMap L N (algebraMap B L b)))
    rw [← IsScalarTower.algebraMap_apply N V K, ← IsScalarTower.algebraMap_apply L N K,
      ← IsScalarTower.algebraMap_apply B L K]
  have hzQ : algebraMap L N z ∈ Q := by
    change z ∈ Q.under L
    rwa [hQL]
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hzQ
    exact hz ((map_eq_zero_iff _ hiN).mp hzQ)
  let : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain N hQne V
  have hVfrac : IsFractionRing V K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl V K
  let cV : CommRing V := inferInstance
  let dV : IsDomain V := inferInstance
  let aBV : Algebra B V := inferInstance
  let aVK : Algebra V K := inferInstance
  let tBV : IsScalarTower B V K := inferInstance
  let lV : IsLocalRing V := inferInstance
  refine ⟨V, cV, dV, aBV, aVK, tBV, hVfrac, inferInstance, lV, ?_⟩
  refine ⟨fun b hb => ?_⟩
  by_contra hm
  change b ∈ maximalIdeal B at hm
  have h₁ : algebraMap B L b ∈ maximalIdeal L := by
    intro hbu
    exact (mem_nonunits_iff.mp hm) (IsUnit.of_map (algebraMap B L) b hbu)
  have h₂ : algebraMap L N (algebraMap B L b) ∈ Q := by
    change algebraMap B L b ∈ Q.under L
    rwa [hQL]
  have h₃ : algebraMap B V b ∈ maximalIdeal V := by
    rw [IsScalarTower.algebraMap_apply B N V, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ h₂
  exact (mem_nonunits_iff.mp h₃) hb

omit [IsDomain B] in
/-- Every Noetherian local domain of positive dimension admits a dominating DVR
in its fraction field. The local homomorphism in the conclusion records domination. -/
theorem exists_dvr_dominating [IsNoetherianRing B] [IsLocalRing B]
    (hnf : ¬ IsField B) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : Algebra B V) (_ : Algebra V K)
      (_ : IsScalarTower B V K), IsFractionRing V K ∧ IsDiscreteValuationRing V ∧
        ∃ _ : IsLocalRing V, IsLocalHom (algebraMap B V) := by
  classical
  obtain ⟨g, hg⟩ := (maximalIdeal B).fg_of_isNoetherianRing
  set f := algebraMap B K with hf
  have hinj : Function.Injective f := IsFractionRing.injective B K
  have h𝔪 : maximalIdeal B ≠ ⊥ := fun h => hnf (isField_iff_maximalIdeal_eq.mpr h)
  have hne : (g.filter (· ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply h𝔪
    rw [← hg, Ideal.span_eq_bot]
    intro y hy
    simpa using h hy
  obtain ⟨W, hWB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  set v := W.valuation
  obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image (g.filter (· ≠ 0)) (fun y => v (f y)) hne
  rw [Finset.mem_filter] at hz
  have hz0 : f z ≠ 0 := (map_ne_zero_iff f hinj).mpr hz.2
  have hzm : z ∈ maximalIdeal B := hg ▸ Ideal.subset_span hz.1
  have hvz : v (f z) < 1 := by
    rw [← show ((⟨f z, hWB z⟩ : W) : K) = f z from rfl, ← W.valuation_lt_one_iff]
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal z).mp hzm (hloc.map_nonunit z hu)
  have hzinv : (f z)⁻¹ ∉ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, not_le]
    exact one_lt_inv₀ ((Valuation.pos_iff v).mpr hz0) |>.mpr hvz
  have hq : ∀ y ∈ g, f y / f z ∈ W := by
    intro y hy
    rw [← W.valuation_le_one_iff, map_div₀]
    by_cases hy0 : y = 0
    · simp [hy0]
    exact div_le_one_of_le₀ (hzmax y (Finset.mem_filter.mpr ⟨hy, hy0⟩)) zero_le
  -- `C₀ = B[g/z] ⊆ W`
  set Q : Finset K := g.image fun y => f y / f z
  set C₀ := Algebra.adjoin B (Q : Set K)
  let WB : Subalgebra B K :=
    { toSubsemiring := W.toSubring.toSubsemiring
      algebraMap_mem' := hWB }
  have hC₀W : C₀ ≤ WB := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hq y hy
  have hC₀ft : Algebra.FiniteType B C₀ := by
    rw [← Subalgebra.fg_iff_finiteType]; exact ⟨Q, rfl⟩
  have : IsNoetherianRing C₀ := Algebra.FiniteType.isNoetherianRing B C₀
  let z' : C₀ := algebraMap B C₀ z
  have hz'K : (z' : K) = f z := rfl
  have hz'0 : z' ≠ 0 := fun h => hz0 (by rw [← hz'K, h]; rfl)
  have hspan : Ideal.span {z'} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    apply hzinv
    have h1 : f z * (u : K) = 1 := by rw [← hz'K]; exact_mod_cast congrArg Subtype.val hu'
    rw [(mul_eq_one_iff_inv_eq₀ hz0).mp h1]
    exact hC₀W u.property
  obtain ⟨M, hM, hzM⟩ := Ideal.exists_le_maximal _ hspan
  obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le hzM
  let : P.IsPrime := hPmin.1.1
  have h𝔪P : (maximalIdeal B).map (algebraMap B C₀) ≤ P := by
    refine le_trans ?_ hPmin.1.2
    rw [← hg, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    refine ⟨⟨f y / f z, Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hy))⟩, ?_⟩
    apply Subtype.ext
    change f y / f z * f z = f y
    rw [div_mul_cancel₀ _ hz0]
  have hht : P.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {z'}) P hPmin
  let L := Localization.AtPrime P
  let : IsFractionRing C₀ K := J2LocalDomain.isFractionRing_subalgebra C₀
  have hBL (b : B) : algebraMap B L b = algebraMap C₀ L (algebraMap B C₀ b) :=
    IsScalarTower.algebraMap_apply B C₀ L b
  let : Algebra L K := IsLocalization.localizationAlgebraOfSubmonoidLe L K P.primeCompl
    (nonZeroDivisors C₀) P.primeCompl_le_nonZeroDivisors
  let : IsScalarTower C₀ L K := IsLocalization.localization_isScalarTower_of_submonoid_le L K
    P.primeCompl (nonZeroDivisors C₀) P.primeCompl_le_nonZeroDivisors
  let : IsScalarTower B L K := IsScalarTower.of_algebraMap_eq fun b => by
    change f b = algebraMap L K (algebraMap C₀ L (algebraMap B C₀ b))
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  let : IsFractionRing L K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl L K
  let : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  let : Ring.KrullDimLE 1 L := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height P L]
    exact_mod_cast hht
  let : Ring.DimensionLEOne L := ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩
  let : IsLocalHom (algebraMap B L) := by
    refine ⟨fun b hb => ?_⟩
    by_contra hm
    change b ∈ maximalIdeal B at hm
    have h₁ : algebraMap B L b ∈ maximalIdeal L := by
      rw [hBL, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (h𝔪P (Ideal.mem_map_of_mem _ hm))
    exact (mem_nonunits_iff.mp h₁) hb
  have hzL : algebraMap C₀ L z' ∈ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hPmin.1.2 (Ideal.mem_span_singleton_self z'))
  exact exists_dvr_dominating_dimensionLEOne
    ((map_ne_zero_iff _ (IsLocalization.injective L P.primeCompl_le_nonZeroDivisors)).mpr hz'0) hzL

end DartLean.AtomicCompactDomain

end

-- (merged from DartLean/Slop/RingTheorems/T_102062/NonattainedSeparation.lean)

section

/-! # Atomicity excludes a discrete valuation centred at nonattained separation

With zero conductor the valuation orders of the atoms are bounded by eventual
division by one nonunit denominator. With nonzero conductor, a conductor
element of least order has all its atomic factors in strictly lower grades.
In either case a finite type algebra then contains the leading coefficients
of the relevant products. Division by every deep denominator places the
fraction field of the separation quotient in that algebra, contrary to
nonattainment. -/

namespace DartLean.AtomicCompactDomain

universe u

open IsLocalRing

section Conductor

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

omit [IsLocalRing R] in
theorem exists_deep_nonunit_of_nonattained (hab : IsAB5Star R R)
    (hatt : ¬∃ s : deepDenominators R, chartPrime hab s = separationPrime hab) :
    ∃ s : deepDenominators R, ¬ IsUnit (s : R) := by
  have he : separationPrime hab < chartPrime hab 1 :=
    lt_of_le_of_ne (iInf_le _ _) fun h => hatt ⟨1, h.symm⟩
  obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp he.not_ge
  exact ⟨⟨s, (mem_separationPrime_iff hab s).not.mp hs'⟩,
    fun hu => (chartPrime_isPrime hab 1).ne_top' ((chartPrime hab 1).eq_top_of_isUnit_mem hs hu)⟩

omit [IsLocalRing R] in
theorem mem_conductor_of_deep_mul {x : R} (s : deepDenominators R)
    (h : (s : R) * x ∈ conductor R) : x ∈ conductor R := by
  apply (mem_conductor_iff _).mpr
  intro t
  obtain ⟨q, hq⟩ := (mem_conductor_iff _).mp h (s * t)
  exact ⟨q, mul_left_cancel₀ (deep_nonzero s) (by rwa [← mul_assoc])⟩

theorem conductor_le_separationPrime (hab : IsAB5Star R R)
    (s : deepDenominators R) (hs : ¬IsUnit (s : R)) :
    conductor R ≤ separationPrime hab := by
  intro x hx
  by_contra h
  let t : deepDenominators R := ⟨x, (mem_separationPrime_iff hab x).not.mp h⟩
  obtain ⟨q, hq⟩ := (mem_conductor_iff _).mp hx (t * s)
  have he : 1 = (s : R) * q := mul_left_cancel₀ (deep_nonzero t) (by
    change x * 1 = x * ((s : R) * q)
    rw [mul_one, ← mul_assoc]
    exact hq)
  exact hs (isUnit_iff_exists_inv.mpr ⟨q, he.symm⟩)

end Conductor

section Products

variable {R D V : Type*} [CommRing R] [CommRing D]
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V]
  [Algebra D (ResidueField V)] {π : V} (hπ : Irreducible π)

theorem lead_one : lead hπ (1 : R) = 1 := by
  have h : leadOrder hπ (1 : R) = 0 := by
    by_contra hn
    have hh := (mem_valuationLevel_iff_le hπ (x := (1 : R)) (by simp) 1).mpr
      (Nat.pos_of_ne_zero hn)
    rw [valuationLevel_one hπ.maximalIdeal_eq] at hh
    simp at hh
  simpa using lead_eq_algebraMap_of_order_zero hπ h

theorem lead_pow (x : R) (hx : algebraMap R V x ≠ 0) (n : ℕ) :
    lead hπ (x ^ n) = lead hπ x ^ n := by
  induction n with
  | zero => simp only [pow_zero, lead_one]
  | succ n ih =>
    rw [pow_succ, lead_mul hπ (by rw [map_pow]; exact pow_ne_zero _ hx) hx, ih, pow_succ]

theorem lead_mem_of_factors (E : Subalgebra D (ResidueField V))
    (l : List R) (hl0 : algebraMap R V l.prod ≠ 0)
    (h : ∀ a ∈ l, lead hπ a ∈ E) : lead hπ l.prod ∈ E := by
  induction l with
  | nil => rw [List.prod_nil, lead_one]; exact E.one_mem
  | cons a l ih =>
    simp only [List.prod_cons, map_mul, mul_ne_zero_iff] at hl0 ⊢
    rw [lead_mul hπ hl0.1 hl0.2]
    exact E.mul_mem (h a List.mem_cons_self)
      (ih hl0.2 fun a ha => h a (List.mem_cons_of_mem _ ha))

end Products

section Exclusion

variable {R V : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V]

/-- At nonattainment, a DVR with centre the nonzero separation prime is
incompatible with atomicity. -/
theorem false_of_nonattained_of_dvr (hlc : IsLinearlyCompact R R)
    (hatt : ¬∃ s : deepDenominators R, chartPrime hlc.isAB5Star s = separationPrime hlc.isAB5Star)
    (hP0 : separationPrime hlc.isAB5Star ≠ ⊥)
    (hatomic : ∀ r : R, r ≠ 0 → ¬ IsUnit r →
      ∃ l : List R, (∀ a ∈ l, Irreducible a) ∧ l.prod = r)
    (hcenter : (maximalIdeal V).comap (algebraMap R V) = separationPrime hlc.isAB5Star)
    (hinj : Function.Injective (algebraMap R V)) : False := by
  classical
  let P := separationPrime hlc.isAB5Star
  let D := R ⧸ P
  let F := ResidueField V
  let K := FractionRing D
  let : P.IsPrime := separationPrime_isPrime hlc.isAB5Star
  have hker : ∀ x : R, algebraMap R F x = 0 ↔ x ∈ P := by
    intro x
    rw [IsScalarTower.algebraMap_apply R V F]
    change residue V (algebraMap R V x) = 0 ↔ _
    rw [residue_eq_zero_iff]
    exact Iff.of_eq (congrArg (fun I : Ideal R => x ∈ I) hcenter)
  let : Algebra D F := (Ideal.Quotient.lift P (algebraMap R F) (fun x hx => (hker x).mpr hx)).toAlgebra
  let : IsScalarTower R D F := IsScalarTower.of_algebraMap_eq' rfl
  have hDinj : Function.Injective (algebraMap D F) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr ((hker a).mp h)
  let : Algebra K F := (IsLocalization.lift (M := nonZeroDivisors D) (S := K)
    (fun s => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hDinj).mpr
      (nonZeroDivisors.ne_zero s.property)))).toAlgebra
  let : IsScalarTower D K F := IsScalarTower.of_algebraMap_eq fun d =>
    (IsLocalization.lift_eq _ d).symm
  have hsF (s : deepDenominators R) : algebraMap R F (s : R) ≠ 0 := by
    intro h
    exact s.property ((mem_separationPrime_iff hlc.isAB5Star s).mp ((hker s).mp h))
  have hK (E : Subalgebra D F) (hE : E.FG)
      (h : ∀ s : deepDenominators R, (algebraMap R F (s : R))⁻¹ ∈ E) : False := by
    have hh : ∀ z : K, algebraMap K F z ∈ E := by
      intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) z
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      let t : deepDenominators R := ⟨s, (mem_separationPrime_iff hlc.isAB5Star s).not.mp
        (fun hs => nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.mpr hs))⟩
      rw [map_div₀, ← IsScalarTower.algebraMap_apply D K F, ← IsScalarTower.algebraMap_apply D K F,
        div_eq_mul_inv]
      exact E.mul_mem (E.algebraMap_mem _) (h t)
    obtain ⟨d, hd, hdf⟩ := exists_isField_away_of_fractionRing_subset E hE hh
    exact not_isField_away_separationQuotient hlc.isAB5Star hatt d hd hdf
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨s₀, hs₀⟩ := exists_deep_nonunit_of_nonattained hlc.isAB5Star hatt
  have h0 {x : R} (hx : x ≠ 0) (h : x ∉ P) : leadOrder hπ x = 0 := by
    by_contra hn
    have hh := (mem_valuationLevel_iff_le hπ ((map_ne_zero_iff _ hinj).mpr hx) 1).mpr
      (Nat.pos_of_ne_zero hn)
    rw [valuationLevel_one hπ.maximalIdeal_eq, hcenter] at hh
    exact h hh
  have hsV (s : deepDenominators R) : IsUnit (algebraMap R V (s : R)) := by
    by_contra h
    have hm : (s : R) ∈ (maximalIdeal V).comap (algebraMap R V) := (mem_maximalIdeal _).mpr h
    rw [hcenter] at hm
    exact s.property ((mem_separationPrime_iff hlc.isAB5Star s).mp hm)
  have hs0 (s : deepDenominators R) : leadOrder hπ (s : R) = 0 :=
    h0 (deep_nonzero s) ((mem_separationPrime_iff hlc.isAB5Star s).not.mpr s.property)
  have hslead (s : deepDenominators R) : lead hπ (s : R) = algebraMap R F (s : R) :=
    lead_eq_algebraMap_of_order_zero hπ (hs0 s)
  have hmap (x : R) (h : x ≠ 0) : algebraMap R V x ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr h
  by_cases hCb : conductor R = ⊥
  · obtain ⟨N, hN⟩ := eventually_le_mul hlc s₀ (valuationLevel R V π)
      valuationLevel_antitone (valuationLevel_separated hπ hinj)
      (fun _ _ h => (mul_mem_valuationLevel_iff (hsV s₀)).mp h)
    have hbound {a : R} (ha : Irreducible a) : leadOrder hπ a ≤ N := by
      by_contra! h
      have hm := hN (leadOrder hπ a) h.le (mem_leadOrder hπ a)
      obtain ⟨q, hq, he⟩ := Ideal.mem_span_singleton_mul.mp hm
      have hqP : q ∈ P := by
        have h1 := valuationLevel_antitone (by omega : 1 ≤ leadOrder hπ a) hq
        rwa [valuationLevel_one hπ.maximalIdeal_eq, hcenter] at h1
      have hqu : ¬IsUnit q := fun hu => (separationPrime_isPrime hlc.isAB5Star).ne_top'
        (P.eq_top_of_isUnit_mem hqP hu)
      exact (ha.isUnit_or_isUnit (by rw [he]) : IsUnit (s₀ : R) ∨ IsUnit q).elim hs₀ hqu
    obtain ⟨x, hxP, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have hxord : 0 < leadOrder hπ x := by
      have hm : x ∈ valuationLevel R V π 1 := by
        rwa [valuationLevel_one hπ.maximalIdeal_eq, hcenter]
      exact (mem_valuationLevel_iff_le hπ (hmap x hx) 1).mp hm
    obtain ⟨E, hE, hxi, hEm⟩ := exists_fg_algebra_of_bounded_grades (D := D) hπ hlc hsF
      (b := N) (fun _ _ _ => by rw [hCb]; exact bot_le) (lead hπ x)
    have hAll (a : R) (ha : a ≠ 0) : lead hπ a ∈ E := by
      by_cases hu : IsUnit a
      · exact hEm a (by
          rw [h0 ha (fun h => (separationPrime_isPrime hlc.isAB5Star).ne_top'
            (P.eq_top_of_isUnit_mem h hu))]; exact Nat.zero_le _)
      · obtain ⟨l, hl, rfl⟩ := hatomic a ha hu
        exact lead_mem_of_factors hπ E l (hmap _ ha) fun a hm => hEm a (hbound (hl a hm))
    apply hK E hE
    intro s
    obtain ⟨j, hj⟩ := eventually_le_mul hlc s (valuationLevel R V π)
      valuationLevel_antitone (valuationLevel_separated hπ hinj)
      (fun _ _ h => (mul_mem_valuationLevel_iff (hsV s)).mp h)
    have hpw (k : ℕ) : x ^ k ∈ valuationLevel R V π k := by
      induction k with
      | zero => rw [valuationLevel_zero]; trivial
      | succ k ih =>
        rw [pow_succ]
        exact mul_mem_valuationLevel ih ((mem_valuationLevel_iff_le hπ (hmap x hx) 1).mpr hxord)
    obtain ⟨y, -, hy⟩ := Ideal.mem_span_singleton_mul.mp (hj j le_rfl (hpw j))
    have hy0 : y ≠ 0 := by
      intro he
      exact pow_ne_zero j hx (by rw [he, mul_zero] at hy; exact hy.symm)
    have he : algebraMap R F (s : R) * lead hπ y = lead hπ x ^ j := by
      rw [← hslead s, ← lead_mul hπ (hmap s (deep_nonzero s)) (hmap y hy0), hy, lead_pow hπ x (hmap x hx)]
    have he' : (algebraMap R F (s : R))⁻¹ =
        (lead hπ x)⁻¹ ^ j * lead hπ y := by
      apply mul_left_cancel₀ (hsF s)
      rw [mul_inv_cancel₀ (hsF s), mul_left_comm, he, ← mul_pow,
        inv_mul_cancel₀ (lead_ne_zero hπ (hmap x hx)), one_pow]
    rw [he']
    exact E.mul_mem (E.pow_mem hxi _) (hAll y hy0)
  · obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCb
    let A := {n : ℕ | ∃ x ∈ conductor R, x ≠ 0 ∧ leadOrder hπ x = n}
    obtain ⟨j, ⟨x, hx, hx0, hxj⟩, hmin⟩ :=
      (Nat.lt_wfRel.wf.has_min A ⟨leadOrder hπ x₀, x₀, hx₀, hx₀0, rfl⟩)
    have hj : 0 < j := by
      rw [← hxj]
      apply (mem_valuationLevel_iff_le hπ (hmap x hx0) 1).mp
      rw [valuationLevel_one hπ.maximalIdeal_eq, hcenter]
      exact conductor_le_separationPrime hlc.isAB5Star s₀ hs₀ hx
    have hCl (n : ℕ) (hn : n ≤ j) : conductor R ≤ valuationLevel R V π n := by
      intro y hy
      by_cases hy0 : y = 0
      · rw [hy0]; exact zero_mem _
      · apply (mem_valuationLevel_iff_le hπ (hmap y hy0) n).mpr
        exact hn.trans (le_of_not_gt (hmin _ ⟨y, hy, hy0, rfl⟩))
    obtain ⟨E, hE, hxi, hEm⟩ := exists_fg_algebra_of_bounded_grades (D := D) hπ hlc hsF
      (b := j - 1) (fun n _ hn => hCl (n + 1) (by omega)) (lead hπ x)
    have hSmall (y : R) (hy0 : y ≠ 0) (hy : y ∈ conductor R)
        (hyj : leadOrder hπ y = j) : lead hπ y ∈ E := by
      have hyu : ¬ IsUnit y := fun hu => (separationPrime_isPrime hlc.isAB5Star).ne_top'
        (P.eq_top_of_isUnit_mem (conductor_le_separationPrime hlc.isAB5Star s₀ hs₀ hy) hu)
      obtain ⟨l, hl, rfl⟩ := hatomic y hy0 hyu
      apply lead_mem_of_factors hπ E l (hmap _ hy0)
      intro a ha
      apply hEm
      obtain ⟨l₁, l₂, rfl, -⟩ := List.eq_append_cons_of_mem ha
      let w := l₁.prod * l₂.prod
      have he : (l₁ ++ a :: l₂).prod = w * a := by
        rw [List.prod_append, List.prod_cons]; dsimp [w]; ring
      rw [he] at hyj hy0 hy
      have hw0 : w ≠ 0 := fun h => hy0 (by rw [h, zero_mul])
      have hwa := leadOrder_mul hπ (hmap w hw0) (hmap a (hl a ha).ne_zero)
      rw [hwa] at hyj
      by_contra! h
      have hw : leadOrder hπ w = 0 := by omega
      have hwP : w ∉ P := by
        intro hP
        have hm : w ∈ valuationLevel R V π 1 := by
          rwa [valuationLevel_one hπ.maximalIdeal_eq, hcenter]
        have := (mem_valuationLevel_iff_le hπ (hmap w hw0) 1).mp hm
        omega
      let t : deepDenominators R := ⟨w, (mem_separationPrime_iff hlc.isAB5Star w).not.mp hwP⟩
      have haC : a ∈ conductor R := mem_conductor_of_deep_mul t hy
      obtain ⟨q, he⟩ := (mem_conductor_iff _).mp haC s₀
      have hqC := mem_conductor_of_deep_mul s₀ (he ▸ haC)
      have hqu : ¬ IsUnit q := fun hu => (separationPrime_isPrime hlc.isAB5Star).ne_top'
        (P.eq_top_of_isUnit_mem (conductor_le_separationPrime hlc.isAB5Star s₀ hs₀ hqC) hu)
      exact ((hl a ha).isUnit_or_isUnit he).elim hs₀ hqu
    apply hK E hE
    intro s
    obtain ⟨y, hy⟩ := (mem_conductor_iff _).mp hx s
    have hy0 : y ≠ 0 := fun e => hx0 (by rwa [e, mul_zero] at hy)
    have hyC := mem_conductor_of_deep_mul s (hy ▸ hx)
    have hyj : leadOrder hπ y = j := by
      rw [hy, leadOrder_mul hπ (hmap s (deep_nonzero s)) (hmap y hy0), hs0, zero_add] at hxj
      exact hxj
    have he : algebraMap R F (s : R) * lead hπ y = lead hπ x := by
      rw [← hslead s, ← lead_mul hπ (hmap s (deep_nonzero s)) (hmap y hy0), ← hy]
    have he' : (algebraMap R F (s : R))⁻¹ = (lead hπ x)⁻¹ * lead hπ y := by
      apply mul_left_cancel₀ (hsF s)
      rw [mul_inv_cancel₀ (hsF s), mul_left_comm, he, inv_mul_cancel₀ (lead_ne_zero hπ (hmap x hx0))]
    rw [he']
    exact E.mul_mem hxi (hSmall y hy0 hyC hyj)

end Exclusion

section Separation

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- The nonattained separation localization at a nonzero prime is not
Noetherian in an atomic linearly compact domain. -/
theorem not_isNoetherianRing_separationLocalization_of_ne_bot
    (hlc : IsLinearlyCompact R R)
    (hatt : ¬∃ s : deepDenominators R, chartPrime hlc.isAB5Star s = separationPrime hlc.isAB5Star)
    (hP0 : separationPrime hlc.isAB5Star ≠ ⊥)
    (hatomic : ∀ r : R, r ≠ 0 → ¬ IsUnit r →
      ∃ l : List R, (∀ a ∈ l, Irreducible a) ∧ l.prod = r) :
    ¬ IsNoetherianRing (Localization (deepDenominators R)) := by
  let P := separationPrime hlc.isAB5Star
  let : P.IsPrime := separationPrime_isPrime hlc.isAB5Star
  let B := Localization.AtPrime P
  let K := FractionRing R
  let : Algebra B K := IsLocalization.localizationAlgebraOfSubmonoidLe B K P.primeCompl
    (nonZeroDivisors R) P.primeCompl_le_nonZeroDivisors
  let : IsScalarTower R B K := IsLocalization.localization_isScalarTower_of_submonoid_le B K
    P.primeCompl (nonZeroDivisors R) P.primeCompl_le_nonZeroDivisors
  let : IsFractionRing B K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    P.primeCompl B K
  have he : deepDenominators R = P.primeCompl := by
    ext x
    exact (mem_separationPrime_iff hlc.isAB5Star x).not.symm
  intro hNoeth
  let : IsNoetherianRing B :=
    (congrArg (fun S : Submonoid R => IsNoetherianRing (Localization S)) he).mp hNoeth
  have hnf : ¬ IsField B := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have hh : algebraMap R B x ∈ maximalIdeal B := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hx
    rw [isField_iff_maximalIdeal_eq.mp h, Ideal.mem_bot] at hh
    exact hx0 ((map_eq_zero_iff _ (IsLocalization.injective B P.primeCompl_le_nonZeroDivisors)).mp hh)
  obtain ⟨V, cV, dV, aBV, aVK, tBV, hF, hV, hvl, hl⟩ :=
    exists_dvr_dominating (B := B) (K := K) hnf
  let : CommRing V := cV
  let : IsDomain V := dV
  let : Algebra B V := aBV
  let : Algebra V K := aVK
  let : IsScalarTower B V K := tBV
  let : IsFractionRing V K := hF
  let : IsDiscreteValuationRing V := hV
  let : IsLocalHom (algebraMap B V) := hl
  let : Algebra R V := Algebra.compHom V ((algebraMap B V).comp (algebraMap R B))
  let : IsScalarTower R B V := IsScalarTower.of_algebraMap_eq' rfl
  have hcentre : (maximalIdeal V).comap (algebraMap R V) = P := by
    ext x
    change algebraMap R V x ∈ maximalIdeal V ↔ x ∈ P
    rw [IsScalarTower.algebraMap_apply R B V]
    have hunit (b : B) : algebraMap B V b ∈ maximalIdeal V ↔ b ∈ maximalIdeal B := by
      simp only [mem_maximalIdeal, mem_nonunits_iff]
      exact not_congr ⟨IsUnit.of_map (algebraMap B V) b, IsUnit.map _⟩
    rw [hunit]
    change x ∈ (maximalIdeal B).under R ↔ _
    rw [Localization.AtPrime.under_maximalIdeal]
  have hinj : Function.Injective (algebraMap R V) :=
    (show Function.Injective ((algebraMap B V).comp (algebraMap R B)) from
      (fun a b hab => ?_))
  · exact false_of_nonattained_of_dvr hlc hatt hP0 hatomic hcentre hinj
  · have hinjBV : Function.Injective (algebraMap B V) := by
      apply Function.Injective.of_comp (f := algebraMap V K) (g := algebraMap B V)
      change Function.Injective ((algebraMap V K).comp (algebraMap B V))
      rw [← IsScalarTower.algebraMap_eq B V K]
      exact IsFractionRing.injective B K
    exact IsLocalization.injective B P.primeCompl_le_nonZeroDivisors (hinjBV hab)

end Separation


end DartLean.AtomicCompactDomain

end
