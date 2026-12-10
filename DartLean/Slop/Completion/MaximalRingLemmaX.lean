module

public import DartLean.Slop.Completion.MaximalRingDeep
public import DartLean.Slop.Completion.MaximalRingChart
public import DartLean.Slop.Valuation.NormalGoldmanGlobal
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

universe u

namespace DartLean

/-! # Lemma X: a completely integrally closed maximal local domain is a valuation ring or
Noetherian

Throughout `R` is a commutative ring that is linearly compact in the discrete topology
(`IsLinearlyCompact R R`, Zelinsky's "maximal ring") and `L x = ⋂ₙ xⁿR` (`MaximalRing.powInf`).

* `MaximalRingLemmaX.false_of_shifted_chain` (*Lemma A, shifted*): a variant of
  `MaximalRing.false_of_saturated_chain` in which the ideals above level `n` are only controlled
  up to a shift.  With an ACCP-failure chain `zₙ = zₙ₊₁ρₙ` (`L ρₙ = 0`) and
  `qₙ ∈ Qₙ ∖ (ρₙQₙ + Qₙ₊₁)` (Lemma G′, `MaximalRing.le_of_le_sup_mul`), the elements
  `zₙ₊₁qₙ` form an ideal antichain, contradicting Lemma A0 (`MaximalRing.not_antichain`).
* `MaximalRingLemmaX.isNoetherianRing_of_addVal` (*Theorem Z*): let `R` be a linearly compact
  domain with an injective map `f : R → D` into a DVR whose valuation `v = addVal ∘ f` takes the
  value `1`, and with `L ρ = 0` for every nonzero nonunit `ρ` with `v ρ = 0`.  Then `R` is
  Noetherian.  Along a divisibility chain `v(zₙ)` is an antitone `ℕ∞`-sequence of finite values,
  so it is eventually constant and from then on every `v(ρₙ) = 0`; the ideals
  `Qₙ = {v ≥ n}` and `Q'ₙ = {v ≥ n + v(z)}` feed the shifted Lemma A.
* `MaximalRingLemmaX.valuationRing_or_isNoetherianRing` (*Corollary X / Lemma X*): a linearly
  compact local domain that is completely integrally closed (every almost integral element of
  the fraction field lies in `R`) is a valuation ring or Noetherian.  Proof: `R` is integrally
  closed (`IsIntegral.isAlmostIntegral`) and `L x = 0` for every nonzero nonunit `x` (if
  `0 ≠ t ∈ L x` then `x⁻¹` is almost integral).  If every nonzero prime is maximal, the Goldman
  condition `K = R[1/a]` holds for any `0 ≠ a ∈ 𝔪`, `R ⧸ aR` is linearly compact hence of finite
  Goldie dimension, and `NormalGoldman.valuationRing_of_hasFiniteUniformDimension` makes `R` a
  valuation ring.
  Otherwise take a nonzero non-maximal prime `P ∋ x ≠ 0` and `Q ⊆ P` minimal over `xR`.  `R_Q` is
  Noetherian (`MaximalRing.isNoetherianRing_localization`), integrally closed, and its maximal
  ideal is minimal over the principal ideal `(x)`, so it has height one (Krull) and `R_Q` is a DVR.
  Theorem Z finishes.  The argument only uses "integrally closed and `L x = 0` for every nonzero
  nonunit `x`", which is `valuationRing_or_isNoetherianRing_of_powInf`.

The proof avoids a general height-one-prime argument, a Noetherian `S[1/s]` step, and the
leading-coefficient modules of a chain argument: `MaximalRing.le_of_le_sup_mul` applied to
`Qₙ ⊇ Qₙ₊₁` supplies what is needed, and only the minimal prime over one element is localized.

Linear-compactness background: D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math.
75 (1953) 79–90.
-/

namespace MaximalRingLemmaX

open IsLocalRing MaximalRing IsDiscreteValuationRing

variable {R : Type u} [CommRing R]

/-- Let `zₙ = zₙ₊₁ρₙ` with `L ρₙ = 0`, let `Qₙ` be strictly
decreasing and `Q'ₙ` decreasing, with `zₙ₊₁Qₙ ⊆ Q'ₙ`, `zₙ₊₁r ∈ Q'ₙ₊₁ → r ∈ Qₙ₊₁` and
`ρₙr ∈ Qₙ → r ∈ Qₙ`.  This is impossible in a linearly compact ring. -/
theorem false_of_shifted_chain (hlc : IsLinearlyCompact R R) {z ρ : ℕ → R}
    (hz : ∀ n, z n = z (n + 1) * ρ n) (hρ : ∀ n, powInf (ρ n) = ⊥) (Q Q' : ℕ → Ideal R)
    (hQ : ∀ n, Q (n + 1) < Q n) (hQ' : Antitone Q')
    (hzQ : ∀ n q, q ∈ Q n → z (n + 1) * q ∈ Q' n)
    (hsatz : ∀ n r, z (n + 1) * r ∈ Q' (n + 1) → r ∈ Q (n + 1))
    (hsatρ : ∀ n r, ρ n * r ∈ Q n → r ∈ Q n) : False := by
  classical
  have hex : ∀ n, ∃ q ∈ Q n, q ∉ Ideal.span {ρ n} * Q n ⊔ Q (n + 1) := by
    intro n
    by_contra! hcon
    exact (hQ n).not_ge (le_of_le_sup_mul hlc (hρ n) hcon)
  choose q hqQ hqn using hex
  let a : ℕ → R := fun n => z (n + 1) * q n
  refine not_antichain hlc a fun n hn => ?_
  have hsplit : Ideal.span (a '' {i | i ≠ n}) ≤ Ideal.span {z n} ⊔ Q' (n + 1) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases lt_or_gt_of_ne (show i ≠ n from hi) with hlt | hgt
    · refine Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ?_)
      exact (dvd_of_chain hz (show i + 1 ≤ n by omega)).trans (dvd_mul_right _ _)
    · exact Ideal.mem_sup_right (hQ' (show n + 1 ≤ i by omega) (hzQ i _ (hqQ i)))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsplit hn)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  have e1 : z (n + 1) * (q n - ρ n * s) = v := by
    rw [hz n] at huv; simp only [a] at huv; linear_combination -huv
  have h1 : q n - ρ n * s ∈ Q (n + 1) := hsatz n _ (e1 ▸ hv)
  have h2 : ρ n * s ∈ Q n := by
    have := (Q n).sub_mem (hqQ n) ((hQ n).le h1)
    simpa using this
  refine hqn n ?_
  have : q n = ρ n * s + (q n - ρ n * s) := by ring
  rw [this]
  exact Submodule.add_mem_sup
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hsatρ n s h2)) h1

section TheoremZ

variable {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] (f : R →+* D)

/-- The ideal `{r | c ≤ v(f r)}`. -/
def vIdeal (c : ℕ∞) : Ideal R where
  carrier := {r | c ≤ addVal D (f r)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (le_min ha hb).trans addVal_add
  zero_mem' := by simp
  smul_mem' c' r hr := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, addVal_mul] at *
    exact hr.trans le_add_self

theorem mem_vIdeal {c : ℕ∞} {r : R} : r ∈ vIdeal f c ↔ c ≤ addVal D (f r) := Iff.rfl

/-- A linearly compact domain `R` with an injective map `f` into a DVR whose
valuation takes the value `1` on `R`, and with `L ρ = 0` for every nonzero nonunit `ρ` of
valuation `0`, is Noetherian. -/
theorem isNoetherianRing_of_addVal [IsDomain R] (hlc : IsLinearlyCompact R R)
    (hf : Function.Injective f) {ϖ : R} (hϖ : addVal D (f ϖ) = 1)
    (hL : ∀ ρ : R, ρ ≠ 0 → ¬ IsUnit ρ → IsUnit (f ρ) → powInf ρ = ⊥) : IsNoetherianRing R := by
  by_contra hN
  obtain ⟨z, ρ, hz0, hz, hρ⟩ := exists_divisibility_chain hlc hN
  set v : R → ℕ∞ := fun r => addVal D (f r) with hv
  have hvmul : ∀ a b, v (a * b) = v a + v b := fun a b => by simp [hv]
  have hzn : ∀ n, z n ≠ 0 := fun n h => hz0 (by
    obtain ⟨c, hc⟩ := dvd_of_chain hz (Nat.zero_le n); rw [hc, h, zero_mul])
  have hvfin : ∀ n, v (z n) ≠ ⊤ := fun n => by
    simp only [hv, ne_eq, addVal_eq_top_iff]
    exact (map_ne_zero_iff f hf).mpr (hzn n)
  -- `v (z n)` attains its minimum at some `N`
  obtain ⟨_, ⟨N, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := ℕ∞)).has_min (Set.range fun n => v (z n)) ⟨_, 0, rfl⟩
  have hmin' : ∀ n, v (z N) ≤ v (z n) := fun n => not_lt.mp (hmin _ ⟨n, rfl⟩)
  set k := v (z N) with hk
  have hrec : ∀ n, v (z n) = v (z (n + 1)) + v (ρ n) := fun n => by rw [← hvmul, ← hz]
  have hzk : ∀ n, v (z (N + n)) = k := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      refine le_antisymm ?_ (hmin' _)
      calc v (z (N + (n + 1))) ≤ v (z (N + n + 1)) + v (ρ (N + n)) := le_self_add
        _ = k := by rw [← hrec, ih]
  have hρ0 : ∀ n, v (ρ (N + n)) = 0 := by
    intro n
    have h := hrec (N + n)
    rw [hzk n, show N + n + 1 = N + (n + 1) by ring, hzk (n + 1)] at h
    exact (WithTop.add_left_inj (hvfin N)).mp (h.symm.trans (add_zero k).symm)
  have hρu : ∀ n, IsUnit (f (ρ (N + n))) := fun n => addVal_eq_zero_iff.mp (hρ0 n)
  refine false_of_shifted_chain hlc (z := fun n => z (N + n)) (ρ := fun n => ρ (N + n))
    (fun n => hz (N + n)) (fun n => hL _ (hρ _).1 (hρ _).2 (hρu n))
    (fun n => vIdeal f n) (fun n => vIdeal f (n + k)) ?_ ?_ ?_ ?_ ?_
  · intro n
    refine lt_of_le_of_ne (fun r hr => (mem_vIdeal f).mpr
      (le_trans (by exact_mod_cast Nat.le_succ n) ((mem_vIdeal f).mp hr))) fun heq => ?_
    have h1 : ϖ ^ n ∈ vIdeal f n := by simp [mem_vIdeal, hϖ]
    rw [← heq, mem_vIdeal] at h1
    replace h1 : ((n + 1 : ℕ) : ℕ∞) ≤ n := by simpa [hϖ] using h1
    exact absurd h1 (by exact_mod_cast Nat.not_succ_le_self n)
  · intro n m hnm r hr
    replace hr : (m : ℕ∞) + k ≤ addVal D (f r) := hr
    exact (mem_vIdeal f).mpr
      (le_trans (add_le_add_left (show (n : ℕ∞) ≤ m by exact_mod_cast hnm) k) hr)
  · intro n q hq
    change _ ≤ v _
    rw [hvmul, hzk, add_comm]
    exact add_le_add_right hq _
  · intro n r hr
    change _ ≤ v _ at hr
    change _ ≤ v _
    rw [hvmul, hzk, add_comm] at hr
    exact (WithTop.add_le_add_iff_left (hvfin N)).mp hr
  · intro n r hr
    change _ ≤ v _ at hr
    change _ ≤ v _
    rwa [hvmul, hρ0, zero_add] at hr

end TheoremZ

section LemmaX

variable [IsDomain R]

/-- A completely integrally closed domain is integrally closed. -/
theorem isIntegrallyClosed_of_isCic (hcic : IsCic R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  obtain ⟨c, hc, hcx⟩ := hx.isAlmostIntegral
  refine hcic x ⟨c, nonZeroDivisors.ne_zero hc, fun n => ?_⟩
  obtain ⟨r, hr⟩ := hcx n
  exact ⟨r, by rw [hr, Algebra.smul_def]⟩

/-- In a completely integrally closed domain `L x = 0` for every nonzero nonunit `x`: if
`0 ≠ t ∈ L x` then `x⁻¹` is almost integral. -/
theorem powInf_eq_bot_of_isCic (hcic : IsCic R) {x : R} (hx : x ≠ 0) (hxu : ¬ IsUnit x) :
    powInf x = ⊥ := by
  let K := FractionRing R
  by_contra hne
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hinj := IsFractionRing.injective R K
  have hx' : algebraMap R K x ≠ 0 := (map_ne_zero_iff _ hinj).mpr hx
  obtain ⟨s, hs⟩ := hcic (algebraMap R K x)⁻¹ ⟨t, ht0, fun n => by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (mem_powInf.mp ht n)
    refine ⟨r, ?_⟩
    rw [← hr, map_mul, map_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx'),
      mul_one]⟩
  refine hxu (IsUnit.of_mul_eq_one s (hinj ?_))
  rw [map_mul, hs, mul_inv_cancel₀ hx', map_one]

variable [IsLocalRing R]

/-- An integrally closed linearly compact local domain whose only nonzero prime is the maximal
ideal is a valuation ring. -/
theorem valuationRing_of_forall_prime [IsIntegrallyClosed R] (hlc : IsLinearlyCompact R R)
    (h1 : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P = maximalIdeal R) : ValuationRing R := by
  classical
  -- an element lying in every nonzero prime
  obtain ⟨a, ha0, haP⟩ : ∃ a : R, a ≠ 0 ∧ ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → a ∈ P := by
    by_cases hm : maximalIdeal R = ⊥
    · exact ⟨1, one_ne_zero, fun P hP hP0 => absurd ((h1 P hP hP0).trans hm) hP0⟩
    · obtain ⟨a, ham, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
      exact ⟨a, ha0, fun P hP hP0 => (h1 P hP hP0) ▸ ham⟩
  have hdvd : ∀ q : R, q ≠ 0 → ∃ n : ℕ, q ∣ a ^ n := by
    intro q hq
    have : a ∈ (Ideal.span {q}).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro P ⟨hqP, hP⟩
      refine haP P hP fun h => hq ?_
      have := hqP (Ideal.mem_span_singleton_self q)
      rwa [h, Ideal.mem_bot] at this
    obtain ⟨n, hn⟩ := this
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  have hU : HasFiniteUniformDimension R (R ⧸ Ideal.span {a}) :=
    NormalGoldman.hasFiniteUniformDimension_of_isLinearlyCompact
      (hlc.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _))
  exact NormalGoldman.valuationRing_of_hasFiniteUniformDimension (K := FractionRing R) a ha0
    (NormalGoldman.goldman_of_dvd a hdvd) hU

omit [IsLocalRing R] in
/-- If `Q` is minimal over `xR` with `x ≠ 0` and `R_Q` is Noetherian and integrally closed, then
`R_Q` is a DVR: its maximal ideal is minimal over the principal ideal `(x)`, so it has height one
(Krull's principal ideal theorem). -/
theorem isDiscreteValuationRing_localization [IsIntegrallyClosed R] {Q : Ideal R} [Q.IsPrime]
    {x : R} (hx : x ≠ 0) (hQ : Q ∈ (Ideal.span {x}).minimalPrimes)
    [IsNoetherianRing (Localization.AtPrime Q)] :
    IsDiscreteValuationRing (Localization.AtPrime Q) := by
  let D := Localization.AtPrime Q
  let f := algebraMap R D
  have hinj : Function.Injective f := IsLocalization.injective D Q.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed D :=
    isIntegrallyClosed_of_isLocalization D Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have hfx : f x ≠ 0 := (map_ne_zero_iff f hinj).mpr hx
  have hxm : f x ∈ maximalIdeal D := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q D]
    exact Ideal.mem_map_of_mem f (hQ.1.2 (Ideal.mem_span_singleton_self x))
  have hmin : maximalIdeal D ∈ (Ideal.span {f x}).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr (by simpa using hxm)⟩, ?_⟩
    rintro J ⟨hJ, hxJ⟩ hJm
    have hQJ : Q ≤ Ideal.comap f J := by
      refine hQ.2 ⟨Ideal.comap_isPrime f J, Ideal.span_le.mpr ?_⟩ ?_
      · simpa using hxJ (Ideal.mem_span_singleton_self _)
      · exact (Ideal.comap_mono hJm).trans (IsLocalization.AtPrime.under_maximalIdeal D Q).le
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q D]
    exact (Ideal.map_mono hQJ).trans Ideal.map_comap_le
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  have h4 : ∀ P : Ideal D, P ≠ ⊥ → P.IsPrime → P = maximalIdeal D := by
    intro P hP0 hP
    by_contra hne
    have hlt : P < maximalIdeal D := lt_of_le_of_ne (le_maximalIdeal hP.ne_top) hne
    have a1 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hP0)
    have a2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have : (2 : ℕ∞) ≤ 1 :=
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ (⊥ : Ideal D).height + 1 + 1 := by gcongr; simp
        _ ≤ (maximalIdeal D).height := le_trans (by gcongr) a2
        _ ≤ 1 := hht
    exact absurd this (by norm_num)
  have htfae := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain D
  have h41 := htfae.out 4 1
  have hPIR : IsPrincipalIdealRing D := h41.mp
    (show IsIntegrallyClosed D ∧ ∀ P : Ideal D, P ≠ ⊥ → P.IsPrime → P = maximalIdeal D from
      ⟨inferInstance, h4⟩)
  exact { not_a_field' := fun h => hfx (by rwa [h, Ideal.mem_bot] at hxm) }

/-- An integrally closed linearly compact local domain in which
`L x = ⋂ₙ xⁿR = 0` for every nonzero nonunit `x` is a valuation ring or Noetherian. -/
theorem valuationRing_or_isNoetherianRing_of_powInf [IsIntegrallyClosed R]
    (hlc : IsLinearlyCompact R R) (hL : ∀ x : R, x ≠ 0 → ¬ IsUnit x → powInf x = ⊥) :
    ValuationRing R ∨ IsNoetherianRing R := by
  by_cases h1 : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P = maximalIdeal R
  · exact Or.inl (valuationRing_of_forall_prime hlc h1)
  right
  push Not at h1
  obtain ⟨P, hP, hP0, hPm⟩ := h1
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {x} ≤ P from Ideal.span_le.mpr (by simpa using hxP))
  have : Q.IsPrime := hQ.isPrime
  obtain ⟨a, ham, haQ⟩ : ∃ a ∈ maximalIdeal R, a ∉ Q := by
    by_contra! h
    exact hPm (le_antisymm (le_maximalIdeal hP.ne_top) fun a ha => hQP (h a ha))
  have ha0 : a ≠ 0 := fun h => haQ (h ▸ Q.zero_mem)
  have := isNoetherianRing_localization hlc (hL a ha0 ham) Q haQ
  have := isDiscreteValuationRing_localization hx0 hQ
  let D := Localization.AtPrime Q
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective Q.primeCompl π
  have hfr : algebraMap R D r = π * algebraMap R D s := by
    rw [← hrs]; exact (IsLocalization.mk'_spec D r s).symm
  refine isNoetherianRing_of_addVal (algebraMap R D) hlc
    (IsLocalization.injective D Q.primeCompl_le_nonZeroDivisors) (ϖ := r) ?_
    fun ρ hρ hρu _ => hL ρ hρ hρu
  rw [hfr, addVal_mul, addVal_uniformizer hπ,
    addVal_eq_zero_iff.mpr (IsLocalization.map_units D s), add_zero]

/-- A linearly compact (maximal) local domain that is completely integrally closed
is a valuation ring or Noetherian. -/
theorem valuationRing_or_isNoetherianRing' (hlc : IsLinearlyCompact R R) (hcic : IsCic R) :
    ValuationRing R ∨ IsNoetherianRing R :=
  have := isIntegrallyClosed_of_isCic hcic
  valuationRing_or_isNoetherianRing_of_powInf hlc fun _ hx hxu => powInf_eq_bot_of_isCic hcic hx hxu

end LemmaX

/-- The statement used by `T_101936`. -/
theorem valuationRing_or_isNoetherianRing
    {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (hlc : IsLinearlyCompact R R)
    (hcic : ∀ x : FractionRing R, (∃ c : R, c ≠ 0 ∧ ∀ n : ℕ, ∃ r : R,
        algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) c * x ^ n) →
      ∃ r : R, algebraMap R (FractionRing R) r = x) :
    ValuationRing R ∨ IsNoetherianRing R :=
  valuationRing_or_isNoetherianRing' hlc hcic

end MaximalRingLemmaX

end DartLean
