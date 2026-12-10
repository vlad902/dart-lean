module

public import DartLean.Slop.Completion.MaximalRingDeep
public import DartLean.Slop.Modules.CoherentRules
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.Rings.R_130.ReducedIndependence
public import DartLean.Slop.CommutativeAlgebra.NormalConnectedDomain
public import DartLean.Slop.Excellence.RegularLocusCriterion
public import DartLean.Slop.RingProperties.P_141.Def
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

universe u

namespace DartLean

/-! # Punctured-separated linearly compact domains

* `MaximalRing.finite_minimalPrimes`: in a commutative linearly compact ring every ideal has only
  finitely many minimal primes (the reduced quotient has finite uniform dimension, `T_520`, and
  its minimal primes are element annihilators that would otherwise give an infinite orthogonal
  family).
* `MaximalRing.exists_isPrime_ne_bot_notMem` (Krull's principal ideal theorem with prime
  avoidance): a Noetherian local domain of height at least two has, for every `z ≠ 0`, a nonzero
  prime avoiding `z`.
* `MaximalRing.finite_primeSpectrum` (*Theorem Z″*): a linearly compact local domain in which
  `⋂ₙ xⁿR = 0` for every nonzero nonunit `x` is Noetherian or has finite spectrum.  If ACCP
  fails, a divisibility chain `zₙ = zₙ₊₁ρₙ` exists; `false_of_saturated_chain` applied to
  the `z₀`-saturations of `yᵏR` puts `z₀` in every nonzero prime.  Every proper localization
  `R_P` is Noetherian (`isNoetherianRing_localization`), so a nonzero non-maximal prime of
  height `≥ 2` would yield a nonzero prime avoiding `z₀`.  Hence every such prime is minimal
  over `z₀R`, and there are finitely many.
* `MaximalRing.isOpen_regularLocus_of_finite`: with finite spectrum the regular locus is open
  (it is stable under generalization, Stacks 0AFS).

See the module docstring of `MaximalRingAntichain` for the linear-compactness background
(Zelinsky 1953).
-/

namespace MaximalRing

variable {R : Type u} [CommRing R]

/-- A reduced ring of finite uniform dimension has finitely many minimal primes. -/
theorem finite_minimalPrimes_of_isReduced [IsReduced R] (hdim : P_85.left R) :
    (minimalPrimes R).Finite := by
  classical
  have hwf := wellFoundedGT_leftAnnihilator_of_isLeftNonsingular hdim
    (isLeftNonsingular_of_isReduced (R := R) inferInstance)
  have hann (P : Ideal R) (hP : P ∈ minimalPrimes R) :
      ∃ t ∉ P, ∀ x, x * t = 0 ↔ x ∈ P := by
    let : P.IsPrime := hP.1.1
    have : Ring.KrullDimLE 0 (Localization.AtPrime P) :=
      Ring.KrullDimLE.of_isLocalization P hP (Localization.AtPrime P)
    let : Field (Localization.AtPrime P) := Ring.KrullDimLE.isField_of_isReduced.toField
    obtain ⟨t, ht, h⟩ := CoherentRules.exists_ann_eq_ker hwf P
    exact ⟨t, ht, fun x => by rw [h, ← eq_ker_of_mem_minimalPrimes_of_le P hP le_rfl]⟩
  by_contra hinf
  let e : ℕ ↪ minimalPrimes R := (show (minimalPrimes R).Infinite from hinf).natEmbedding
  choose t ht hmul using fun n => hann (e n).val (e n).property
  have horth i j (hij : i ≠ j) : t i * t j = 0 := by
    have hne : (e i : Ideal R) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
    have hnot : ¬ (e i : Ideal R) ≤ e j := fun h =>
      hne (le_antisymm h ((e j).property.2 (e i).property.1 h))
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hnot
    have hp : (e j : Ideal R).IsPrime := (e j).property.1.1
    have hmem : x * t i ∈ (e j : Ideal R) := by
      rw [(hmul i x).mpr hx]
      exact Ideal.zero_mem _
    exact (hmul j (t i)).mpr ((hp.mem_or_mem hmem).resolve_left hx')
  exact not_P_85_of_isReduced_of_orthogonal t
    (fun i h => ht i (h ▸ Ideal.zero_mem _)) horth hdim

/-- In a commutative linearly compact ring every ideal has finitely many minimal primes. -/
theorem finite_minimalPrimes (hlc : IsLinearlyCompact R R) (I : Ideal R) :
    I.minimalPrimes.Finite := by
  let J : Ideal R := I.radical
  let : IsReduced (R ⧸ J) :=
    (Ideal.isRadical_iff_quotient_reduced J).mp (Ideal.radical_isRadical _)
  have hfin := finite_minimalPrimes_of_isReduced (T_520 (hlc.quotient J))
  simpa only [J, Ideal.radical_minimalPrimes] using
    (show J.minimalPrimes.Finite from J.minimalPrimes_eq_comap ▸ hfin.image _)

/-- With finitely many primes, the regular locus is open. -/
theorem isOpen_regularLocus_of_finite [Finite (PrimeSpectrum R)] :
    IsOpen (regularLocus R) := by
  have hstab := stableUnderGeneralization_regularLocus (R := R)
  have hcompl : (regularLocus R)ᶜ = ⋃ z ∈ (regularLocus R)ᶜ, closure {z} := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · exact Set.mem_biUnion hz (subset_closure (Set.mem_singleton z))
    · refine Set.iUnion₂_subset fun z hz y hy hyreg => hz ?_
      exact hstab (specializes_iff_mem_closure.mpr hy) hyreg
  rw [← isClosed_compl_iff, hcompl]
  exact (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure

/-- **Krull's principal ideal theorem + prime avoidance.**  In a Noetherian domain `A` with a
chain of primes `⊥ < P₁ < M`, every nonzero `z` is avoided by some nonzero prime. -/
theorem exists_isPrime_ne_bot_notMem {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {z : A} (hz : z ≠ 0) {P₁ M : Ideal A} [P₁.IsPrime] [M.IsPrime] (h1 : ⊥ < P₁) (h2 : P₁ < M) :
    ∃ Q : Ideal A, Q.IsPrime ∧ Q ≠ ⊥ ∧ z ∉ Q := by
  classical
  by_cases hzP : z ∈ P₁
  swap
  · exact ⟨P₁, inferInstance, h1.ne', hzP⟩
  have hbot : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hM2 : (2 : ℕ∞) ≤ M.height := by
    have a1 := Ideal.height_add_one_le_of_lt_of_isPrime h1
    have a2 := Ideal.height_add_one_le_of_lt_of_isPrime h2
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal A).height + 1 + 1 := by gcongr; simp
      _ ≤ M.height := le_trans (by gcongr) a2
  -- height of a nonzero prime is at least one
  have hpos : ∀ Q : Ideal A, Q.IsPrime → Q ≠ ⊥ → (1 : ℕ∞) ≤ Q.height := by
    intro Q hQ hQ0
    have := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hQ0)
    exact le_trans (by simp) this
  set S := (Ideal.span {z}).minimalPrimes
  have hSfin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hSht : ∀ Q ∈ S, Q.height ≤ 1 := fun Q hQ =>
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ
  have hnot : ¬ ((M : Set A) ⊆ ⋃ Q ∈ (↑hSfin.toFinset : Set (Ideal A)), ((id Q : Ideal A) : Set A)) := by
    intro hsub
    rw [Ideal.subset_union_prime (f := id) ⊥ ⊥ (fun Q hQ _ _ =>
      (hSfin.mem_toFinset.mp hQ).isPrime)] at hsub
    obtain ⟨Q, hQ, hMQ⟩ := hsub
    have := (Ideal.height_mono hMQ).trans (hSht Q (hSfin.mem_toFinset.mp hQ))
    exact absurd (hM2.trans this) (by norm_num)
  obtain ⟨y, hyM, hyS⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_iUnion, id, Set.Finite.coe_toFinset, not_exists,
    exists_prop, not_and] at hyS
  obtain ⟨Q₀, hQ₀S, -⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {z} ≤ P₁ from Ideal.span_le.mpr (by simpa using hzP))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hyS Q₀ hQ₀S (zero_mem _)
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {y} ≤ M from Ideal.span_le.mpr (by simpa using hyM))
  have hQp : Q.IsPrime := hQ.isPrime
  have hyQ : y ∈ Q := hQ.1.2 (Ideal.mem_span_singleton_self y)
  refine ⟨Q, hQp, fun h => hy0 (by simpa [h] using hyQ), fun hzQ => ?_⟩
  obtain ⟨Q', hQ'S, hQ'Q⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {z} ≤ Q from Ideal.span_le.mpr (by simpa using hzQ))
  have hQ'p : Q'.IsPrime := hQ'S.isPrime
  have hQ'0 : Q' ≠ ⊥ := fun h => hz (by
    have := hQ'S.1.2 (Ideal.mem_span_singleton_self z); rwa [h] at this)
  rcases hQ'Q.lt_or_eq with hlt | heq
  · have a := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have b := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ
    have c := hpos Q' hQ'p hQ'0
    have : (2 : ℕ∞) ≤ 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ Q'.height + 1 := by gcongr
        _ ≤ 1 := a.trans b
    exact absurd this (by norm_num)
  · exact hyS Q' hQ'S (heq ▸ hyQ)

/-- `L x = 0` makes the localization at a prime `P ∌ x` Noetherian, and in a local domain such
an `x` exists for every non-maximal prime; then the prime is minimal over any `z` lying in every
nonzero prime. -/
theorem mem_minimalPrimes_of_forall [IsDomain R] [IsLocalRing R] (hlc : IsLinearlyCompact R R)
    (hL : ∀ x : R, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥) {z : R} (hz : z ≠ 0)
    (hzP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → z ∈ P) (P : Ideal R) [hP : P.IsPrime]
    (hP0 : P ≠ ⊥) (hPm : P ≠ IsLocalRing.maximalIdeal R) :
    P ∈ (Ideal.span {z}).minimalPrimes := by
  refine ⟨⟨hP, Ideal.span_le.mpr (by simpa using hzP P hP hP0)⟩, ?_⟩
  rintro P' ⟨hP', hzP'⟩ hP'P
  by_contra hne
  have hlt : P' < P := lt_of_le_of_ne hP'P fun h => hne (h ▸ le_rfl)
  -- an element of `𝔪 ∖ P`
  obtain ⟨a, ham, haP⟩ : ∃ a ∈ IsLocalRing.maximalIdeal R, a ∉ P := by
    by_contra! h
    exact hPm (le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) h)
  have ha0 : a ≠ 0 := fun h => haP (h ▸ zero_mem P)
  have hNoeth := isNoetherianRing_localization hlc (hL a ha0 ham) P haP
  let A := Localization.AtPrime P
  let f := algebraMap R A
  have hinj : Function.Injective f := IsLocalization.injective A P.primeCompl_le_nonZeroDivisors
  have hdisj : Disjoint (P.primeCompl : Set R) P' := by
    rw [Set.disjoint_left]; intro x hx hx'; exact hx (hP'P hx')
  let P₁ : Ideal A := P'.map f
  have hP₁ : P₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl A P' hP' hdisj
  have hP₁c : P₁.comap f = P' :=
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl A hP' hdisj
  have hMc : (IsLocalRing.maximalIdeal A).comap f = P :=
    IsLocalization.AtPrime.under_maximalIdeal A P
  have hP'0 : P' ≠ ⊥ := fun h => hz (by
    have := hzP' (Ideal.mem_span_singleton_self z); rwa [h] at this)
  have h1 : ⊥ < P₁ := bot_lt_iff_ne_bot.mpr fun h => hP'0 (by
    rw [← hP₁c, h, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hinj])
  have h2 : P₁ < IsLocalRing.maximalIdeal A := lt_of_le_of_ne
    (IsLocalRing.le_maximalIdeal hP₁.ne_top) fun h => by
      rw [← hP₁c, h, hMc] at hlt; exact lt_irrefl _ hlt
  obtain ⟨Q, hQ, hQ0, hzQ⟩ := exists_isPrime_ne_bot_notMem
    (show f z ≠ 0 from fun h => hz (hinj (h.trans (map_zero f).symm))) h1 h2
  refine hzQ ?_
  have hQc : (Q.comap f).IsPrime := Ideal.comap_isPrime f Q
  refine Ideal.mem_comap.mp (hzP _ hQc fun h => hQ0 ?_)
  have hmc : (Q.comap f).map f = Q := IsLocalization.map_under P.primeCompl A Q
  rw [← hmc, h, Ideal.map_bot]

/-- A non-Noetherian linearly compact local domain in which `⋂ₙ xⁿR = 0` for
every nonzero nonunit `x` has finitely many primes. -/
theorem finite_primeSpectrum [IsDomain R] [IsLocalRing R] (hlc : IsLinearlyCompact R R)
    (hL : ∀ x : R, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥) (hN : ¬ IsNoetherianRing R) :
    Finite (PrimeSpectrum R) := by
  obtain ⟨z, ρ, hz0, hz, hρ⟩ := exists_divisibility_chain hlc hN
  have hρL : ∀ n, powInf (ρ n) = ⊥ := fun n => hL _ (hρ n).1 (hρ n).2
  -- `z₀` lies in every nonzero prime
  have hzP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → z 0 ∈ P := by
    intro P hP hP0
    by_contra hz0P
    obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    let Q : ℕ → Ideal R := fun k =>
      { carrier := {r | ∃ j : ℕ, z 0 ^ j * r ∈ Ideal.span {y ^ k}}
        add_mem' := by
          rintro r s ⟨j, hj⟩ ⟨i, hi⟩
          refine ⟨j + i, ?_⟩
          have : z 0 ^ (j + i) * (r + s) = z 0 ^ i * (z 0 ^ j * r) + z 0 ^ j * (z 0 ^ i * s) := by
            ring
          rw [this]
          exact add_mem (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hi)
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c r ⟨j, hj⟩
          refine ⟨j, ?_⟩
          have : z 0 ^ j * (c • r) = c * (z 0 ^ j * r) := by rw [smul_eq_mul]; ring
          rw [this]
          exact Ideal.mul_mem_left _ _ hj }
    have hmemQ : ∀ k r, r ∈ Q k ↔ ∃ j : ℕ, z 0 ^ j * r ∈ Ideal.span {y ^ k} := fun _ _ => Iff.rfl
    refine false_of_saturated_chain hlc hz hρL Q (fun k => lt_of_le_of_ne ?_ ?_) ?_
    · intro r hr
      obtain ⟨j, hj⟩ := (hmemQ _ _).mp hr
      exact (hmemQ _ _).mpr ⟨j, span_pow_antitone y (Nat.le_succ k) hj⟩
    · intro heq
      have hyk : y ^ k ∈ Q k := (hmemQ _ _).mpr ⟨0, by simp⟩
      rw [← heq] at hyk
      obtain ⟨j, hj⟩ := (hmemQ _ _).mp hyk
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hj
      have hyk0 : y ^ k ≠ 0 := pow_ne_zero _ hy0
      have : z 0 ^ j = y * t := by
        apply mul_right_cancel₀ hyk0
        rw [← ht]; ring
      exact hz0P (hP.mem_of_pow_mem j (this ▸ Ideal.mul_mem_right _ _ hyP))
    · intro k r ⟨j, hj⟩
      exact ⟨j + 1, by rw [pow_succ, mul_assoc]; exact hj⟩
  -- the spectrum is finite
  have hfin := finite_minimalPrimes hlc (Ideal.span {z 0})
  have hsub : (Set.range PrimeSpectrum.asIdeal : Set (Ideal R)) ⊆
      {⊥, IsLocalRing.maximalIdeal R} ∪ (Ideal.span {z 0}).minimalPrimes := by
    rintro _ ⟨p, rfl⟩
    by_cases h0 : p.asIdeal = ⊥
    · exact Or.inl (Or.inl h0)
    by_cases hm : p.asIdeal = IsLocalRing.maximalIdeal R
    · exact Or.inl (Or.inr hm)
    exact Or.inr (mem_minimalPrimes_of_forall hlc hL hz0 hzP p.asIdeal h0 hm)
  have : Finite (Set.range (PrimeSpectrum.asIdeal (R := R))) :=
    ((Set.toFinite _).union hfin |>.subset hsub).to_subtype
  exact Finite.of_injective (fun p => (⟨p.asIdeal, p, rfl⟩ : Set.range PrimeSpectrum.asIdeal))
    fun p q h => PrimeSpectrum.ext (congrArg Subtype.val h)

end MaximalRing

end DartLean
