module

public import DartLean.Slop.Completion.MaximalRingJ1
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

@[expose] public section

universe u

namespace DartLean

/-! # Finite-dimensional linearly compact rings are J-1

Reduction of `MaximalRing.isOpen_regularLocus_of_isDomain` to arbitrary commutative linearly
compact rings of finite Krull dimension, and the catenary corollary.

* `MaximalRing.exists_mem_supp_subset` (*closed supports*): in a finite-dimensional linearly
  compact ring, the support `{q | ∃ x ∈ I, ann x ⊆ q}` of an ideal `I` is the support `V(ann w)`
  of a single `w ∈ I`.  The minimal points of the support are finitely many above each element
  annihilator; each chosen witness `xₜ` is multiplied by powers of elements to kill it at the
  other minimal points over its annihilator, and the congruences `w ≡ x′ₜ` (modulo the kernel of
  `R → R_t`) are solved by linear compactness.
* `MaximalRing.isOpen_regularLocus` (*Theorem M*): at a regular prime `p` with minimal prime
  `p₁ ⊆ p`, the ideal `p₁` vanishes on a basic open `D(h) ∋ p` avoiding the other minimal primes,
  and there the local rings of `R` are those of the linearly compact domain `R ⧸ p₁`.
* `MaximalRing.exists_dimLE_of_catenary`: a catenary linearly compact ring is finite-dimensional
  (finitely many minimal and maximal primes, and chains between two fixed primes are bounded).

No published source is known; these arguments are this project's own.
-/

namespace MaximalRing

variable {R : Type u} [CommRing R]

/-- The annihilator of an element. -/
def ann (x : R) : Ideal R where
  carrier := {s | s * x = 0}
  add_mem' {a b} ha hb := by
    change a * x = 0 at ha; change b * x = 0 at hb
    change (a + b) * x = 0; rw [add_mul, ha, hb, add_zero]
  zero_mem' := zero_mul x
  smul_mem' c s hs := by
    change s * x = 0 at hs; change c * s * x = 0; rw [mul_assoc, hs, mul_zero]

theorem mem_ann {x s : R} : s ∈ ann x ↔ s * x = 0 := Iff.rfl

/-- The elements vanishing in `R_q`. -/
def vanish (q : PrimeSpectrum R) : Ideal R where
  carrier := {y | ∃ u ∉ q.asIdeal, u * y = 0}
  add_mem' {a b} ha hb := by
    obtain ⟨u, hu, hua⟩ := ha
    obtain ⟨v, hv, hvb⟩ := hb
    refine ⟨u * v, fun h => (q.isPrime.mem_or_mem h).elim hu hv, ?_⟩
    linear_combination v * hua + u * hvb
  zero_mem' := ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), mul_zero 1⟩
  smul_mem' c y hy := by
    obtain ⟨u, hu, huy⟩ := hy
    exact ⟨u, hu, by rw [smul_eq_mul, mul_left_comm, huy, mul_zero]⟩

theorem mem_vanish {q : PrimeSpectrum R} {y : R} : y ∈ vanish q ↔ ∃ u ∉ q.asIdeal, u * y = 0 :=
  Iff.rfl

theorem mem_vanish_iff_not_le {q : PrimeSpectrum R} {y : R} :
    y ∈ vanish q ↔ ¬ ann y ≤ q.asIdeal := by
  rw [mem_vanish, not_le_iff_exists_mem_notMem]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, h, hu⟩, fun ⟨u, h, hu⟩ => ⟨u, hu, h⟩⟩

/-- The support of an ideal. -/
def supp (I : Ideal R) : Set (PrimeSpectrum R) := {q | ∃ x ∈ I, ann x ≤ q.asIdeal}

theorem wellFoundedLT_of_dimLE {n : ℕ} (h : DimLE R n) : WellFoundedLT (PrimeSpectrum R) := by
  rw [WellFoundedLT, wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hanti : StrictAnti f := strictAnti_nat_of_succ_lt hf
  let t : LTSeries (PrimeSpectrum R) := LTSeries.mk (n + 1) (fun i => f (n + 1 - i)) fun i j hij =>
    hanti (by have := j.isLt; have : (i : ℕ) < j := hij; omega)
  have := h t
  have hl : t.length = n + 1 := rfl
  omega

/-- **Closed supports.** -/
theorem exists_mem_supp_subset (hlc : IsLinearlyCompact R R) {n : ℕ} (hdim : DimLE R n)
    (I : Ideal R) : ∃ w ∈ I, ∀ q ∈ supp I, ann w ≤ q.asIdeal := by
  classical
  have := wellFoundedLT_of_dimLE hdim
  let T : Set (PrimeSpectrum R) := {t | t ∈ supp I ∧ ∀ q ∈ supp I, q ≤ t → q = t}
  have below : ∀ q ∈ supp I, ∃ t ∈ T, t ≤ q := by
    intro q hq
    obtain ⟨t, ⟨htS, htq⟩, hmin⟩ := (wellFounded_lt (α := PrimeSpectrum R)).has_min {q' | q' ∈ supp I ∧ q' ≤ q} ⟨q, hq, le_rfl⟩
    refine ⟨t, ⟨htS, fun q' hq' hle => ?_⟩, htq⟩
    by_contra hne
    exact hmin q' ⟨hq', hle.trans htq⟩ (lt_of_le_of_ne hle hne)
  have hTx : ∀ t : T, ∃ x ∈ I, ann x ≤ t.val.asIdeal := fun t => t.property.1
  choose x hxI hxt using hTx
  -- minimal points of the support are incomparable
  have hincomp : ∀ t t' : T, t' ≠ t → ¬ t'.val ≤ t.val := fun t t' hne hle =>
    hne (Subtype.ext (t.property.2 t' t'.property.1 hle))
  -- killing at another minimal point
  have kill : ∀ t t' : T, t' ≠ t → ann (x t) ≤ t'.val.asIdeal →
      ∃ s ∈ t'.val.asIdeal, s ∉ t.val.asIdeal ∧ ∃ k : ℕ, ∃ u ∉ t'.val.asIdeal, u * s ^ k * x t = 0 := by
    intro t t' hne hle
    obtain ⟨s, hs, hst⟩ := not_le_iff_exists_mem_notMem.mp
      (show ¬ t'.val.asIdeal ≤ t.val.asIdeal from hincomp t t' hne)
    refine ⟨s, hs, hst, ?_⟩
    by_contra! hcon
    let M : Submonoid R := t'.val.asIdeal.primeCompl ⊔ Submonoid.powers s
    have hdisj : Disjoint (ann (x t) : Set R) M := by
      rw [Set.disjoint_left]
      intro m hm hmM
      obtain ⟨u, hu, v, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hmM
      exact hcon k u hu hm
    obtain ⟨q, hq, hleq, hqdisj⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
    have hqS : (⟨q, hq⟩ : PrimeSpectrum R) ∈ supp I := ⟨x t, hxI t, hleq⟩
    have hqle : (⟨q, hq⟩ : PrimeSpectrum R) ≤ t'.val := by
      intro r hr
      by_contra hr'
      exact Set.disjoint_left.mp hqdisj hr (Submonoid.mem_sup_left (show r ∈ t'.val.asIdeal.primeCompl from hr'))
    have heq := t'.property.2 _ hqS hqle
    have hsq : s ∈ q := by
      have : s ∈ (⟨q, hq⟩ : PrimeSpectrum R).asIdeal := by rw [heq]; exact hs
      exact this
    exact Set.disjoint_left.mp hqdisj hsq (Submonoid.mem_sup_right (Submonoid.mem_powers s))
  -- finitely many minimal points over each annihilator
  have hF : ∀ t : T, {t' : T | ann (x t) ≤ t'.val.asIdeal}.Finite := by
    intro t
    refine ((finite_minimalPrimes hlc (ann (x t))).preimage
      (f := fun t' : T => t'.val.asIdeal) (fun a _ b _ h => Subtype.ext (PrimeSpectrum.ext h))).subset ?_
    intro t' ht'
    refine ⟨⟨t'.val.isPrime, ht'⟩, fun q ⟨hq, hleq⟩ hqt => ?_⟩
    have := t'.property.2 ⟨q, hq⟩ ⟨x t, hxI t, hleq⟩ hqt
    change t'.val.asIdeal ≤ q
    rw [← this]
  choose! s hs hst k u hu hkill using kill
  let F : T → Finset T := fun t => ((hF t).toFinset).erase t
  let x' : T → R := fun t => (∏ t' ∈ F t, s t t' ^ k t t') * x t
  have hx'I : ∀ t, x' t ∈ I := fun t => Ideal.mul_mem_left _ _ (hxI t)
  have hx'ann : ∀ t : T, ann (x' t) ≤ t.val.asIdeal := by
    intro t a ha
    have h1 : a * (∏ t' ∈ F t, s t t' ^ k t t') ∈ t.val.asIdeal := by
      apply hxt t
      change a * _ * x t = 0
      rw [mul_assoc]; exact ha
    have hp := t.val.isPrime
    refine (hp.mem_or_mem h1).resolve_right fun hprod => ?_
    obtain ⟨t', ht', hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    have hne : t' ≠ t := Finset.ne_of_mem_erase ht'
    have hle : ann (x t) ≤ t'.val.asIdeal :=
      (hF t).mem_toFinset.mp (Finset.mem_of_mem_erase ht')
    exact hst t t' hne hle (hp.mem_of_pow_mem _ hmem)
  have hx'van : ∀ t t' : T, t' ≠ t → x' t ∈ vanish t'.val := by
    intro t t' hne
    by_cases hle : ann (x t) ≤ t'.val.asIdeal
    · have hmem : t' ∈ F t := Finset.mem_erase.mpr ⟨hne, (hF t).mem_toFinset.mpr hle⟩
      refine ⟨u t t', hu t t' hne hle, ?_⟩
      change u t t' * ((∏ t' ∈ F t, s t t' ^ k t t') * x t) = 0
      rw [← Finset.mul_prod_erase _ _ hmem]
      linear_combination (∏ t'' ∈ (F t).erase t', s t t'' ^ k t t'') * hkill t t' hne hle
    · obtain ⟨v, hv, hvt⟩ := not_le_iff_exists_mem_notMem.mp hle
      exact ⟨v, hvt, by
        change v * ((∏ t' ∈ F t, s t t' ^ k t t') * x t) = 0
        rw [mul_left_comm, (mem_ann.mp hv), mul_zero]⟩
  -- the linear compactness system
  obtain ⟨w, hw⟩ := hlc.system (ι := Option T)
    (fun o => o.elim I fun t => vanish t.val) (fun o => o.elim 0 x') fun S => by
      refine ⟨∑ t ∈ S.preimage some (by simp), x' t, ?_⟩
      rintro (_ | t) ht
      · simpa using Ideal.sum_mem _ fun t _ => hx'I t
      · have htS : t ∈ S.preimage some (by simp) := by simpa using ht
        simp only [Option.elim_some]
        rw [← Finset.add_sum_erase _ _ htS, add_sub_cancel_left]
        exact Ideal.sum_mem _ fun t' ht' => hx'van t' t (Finset.ne_of_mem_erase ht').symm
  refine ⟨w, by simpa using hw none, fun q hq => ?_⟩
  obtain ⟨t, htT, htq⟩ := below q hq
  refine le_trans ?_ htq
  intro a ha
  by_contra hat
  obtain ⟨v, hv, hvw⟩ := (mem_vanish).mp (show w - x' ⟨t, htT⟩ ∈ vanish t from by
    simpa using hw (some ⟨t, htT⟩))
  have : v * a ∈ ann (x' ⟨t, htT⟩) := by
    change v * a * x' ⟨t, htT⟩ = 0
    have ha' : a * w = 0 := ha
    linear_combination v * ha' - a * hvw
  have := hx'ann ⟨t, htT⟩ this
  exact (t.isPrime.mem_or_mem this).elim hv hat

/-- Over a prime `Q` of `R ⧸ I` at which `I` vanishes, `(R ⧸ I)_Q` is the localization of `R` at
the contraction of `Q`. -/
theorem isLocalization_quotient (I : Ideal R) (Q : Ideal (R ⧸ I)) [Q.IsPrime]
    (hvan : ∀ y ∈ I, ∃ u ∉ Q.comap (Ideal.Quotient.mk I), u * y = 0) :
    IsLocalization.AtPrime (Localization.AtPrime Q) (Q.comap (Ideal.Quotient.mk I)) := by
  let S := Localization.AtPrime Q
  have halg : ∀ r : R, algebraMap R S r = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I r) :=
    fun r => IsScalarTower.algebraMap_apply R (R ⧸ I) S r
  refine (isLocalization_iff _ _).mpr ⟨fun y => ?_, fun z => ?_, fun {a b} hab => ?_⟩
  · rw [halg]
    exact IsLocalization.map_units S (⟨Ideal.Quotient.mk I y, y.property⟩ : Q.primeCompl)
  · obtain ⟨⟨a, c⟩, hz⟩ := IsLocalization.surj Q.primeCompl z
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (c : R ⧸ I)
    refine ⟨⟨a', ⟨c', show Ideal.Quotient.mk I c' ∉ Q from hc' ▸ c.property⟩⟩, ?_⟩
    change z * algebraMap R S c' = algebraMap R S a'
    rw [halg, halg, hc']
    exact hz
  · rw [halg, halg] at hab
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q.primeCompl S).mp hab
    obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (c : R ⧸ I)
    have hmem : c' * (a - b) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, hc', mul_sub, hc, sub_self]
    obtain ⟨v, hv, hvy⟩ := hvan _ hmem
    have hc'Q : c' ∉ Q.comap (Ideal.Quotient.mk I) := by
      change Ideal.Quotient.mk I c' ∉ Q; rw [hc']; exact c.property
    refine ⟨⟨v * c', fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hv hc'Q⟩, ?_⟩
    change v * c' * a = v * c' * b
    linear_combination hvy

/-- A dimension bound passes to quotients. -/
theorem dimLE_quotient {n : ℕ} (h : DimLE R n) (I : Ideal R) : DimLE (R ⧸ I) n := by
  intro s
  have hinj : Function.Injective (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
    PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
  have hmono : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
    Monotone.strictMono_of_injective (fun p q hpq => Ideal.comap_mono hpq) hinj
  exact h (s.map _ hmono)

/-- A commutative linearly compact ring of finite Krull dimension is J-1. -/
theorem isOpen_regularLocus (hlc : IsLinearlyCompact R R) {n : ℕ} (hdim : DimLE R n) :
    IsOpen (regularLocus R) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hp
  let A := Localization.AtPrime p.asIdeal
  let f := algebraMap R A
  -- every minimal prime below `p` is the kernel of `R → R_p`
  have hker : ∀ P ∈ minimalPrimes R, P ≤ p.asIdeal → P = (⊥ : Ideal A).comap f := by
    intro P hP hPp
    have hPprime : P.IsPrime := hP.1.1
    have hdisj : Disjoint (p.asIdeal.primeCompl : Set R) P := by
      rw [Set.disjoint_left]; intro r hr hr'; exact hr (hPp hr')
    have h1 : (⊥ : Ideal A).comap f ≤ P := by
      rw [← IsLocalization.under_map_of_isPrime_disjoint p.asIdeal.primeCompl A hPprime hdisj]
      exact Ideal.comap_mono bot_le
    exact le_antisymm (hP.2 ⟨Ideal.comap_isPrime f ⊥, bot_le⟩ h1) h1
  obtain ⟨p₁, hp₁, hp₁p⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal R) ≤ p.asIdeal from bot_le)
  have hp₁prime : p₁.IsPrime := hp₁.1.1
  have hvanp : ∀ y ∈ p₁, ∃ u ∉ p.asIdeal, u * y = 0 := by
    intro y hy
    have : f y = 0 := by
      have := (hker p₁ hp₁ hp₁p).le hy
      simpa using this
    obtain ⟨⟨u, hu⟩, huy⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl A y).mp this
    exact ⟨u, hu, huy⟩
  -- closed support of `p₁`
  obtain ⟨w, hwp₁, hw⟩ := exists_mem_supp_subset hlc hdim p₁
  obtain ⟨u₀, hu₀p, hu₀w⟩ := hvanp w hwp₁
  -- the other minimal primes
  have hmin : (minimalPrimes R).Finite := finite_minimalPrimes hlc ⊥
  have hother : ∀ P ∈ minimalPrimes R, P ≠ p₁ → ∃ g ∈ P, g ∉ p.asIdeal := by
    intro P hP hne
    by_contra! h
    exact hne ((hker P hP h).trans (hker p₁ hp₁ hp₁p).symm)
  choose! g hgP hgp using hother
  let G : R := ∏ P ∈ hmin.toFinset.erase p₁, g P
  have hGp : G ∉ p.asIdeal := by
    intro hG
    obtain ⟨P, hP, hgP'⟩ := Ideal.IsPrime.prod_mem_iff.mp hG
    obtain ⟨hne, hP'⟩ := Finset.mem_erase.mp hP
    exact hgp P (hmin.mem_toFinset.mp hP') hne hgP'
  let h : R := u₀ * G
  have hhp : h ∉ p.asIdeal := fun hh => (p.isPrime.mem_or_mem hh).elim hu₀p hGp
  -- on `D(h)`, `p₁` is the only minimal prime and vanishes
  have hD1 : ∀ q : PrimeSpectrum R, h ∉ q.asIdeal → p₁ ≤ q.asIdeal := by
    intro q hq
    obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal R) ≤ q.asIdeal from bot_le)
    by_cases hPe : P = p₁
    · exact hPe ▸ hPq
    · exfalso
      refine hq (Ideal.mul_mem_left _ _ ?_)
      exact Ideal.IsPrime.prod_mem_iff.mpr ⟨P, Finset.mem_erase.mpr ⟨hPe, hmin.mem_toFinset.mpr hP⟩,
        hPq (hgP P hP hPe)⟩
  have hD2 : ∀ q : PrimeSpectrum R, h ∉ q.asIdeal → ∀ y ∈ p₁, ∃ u ∉ q.asIdeal, u * y = 0 := by
    intro q hq y hy
    have hu₀q : u₀ ∉ q.asIdeal := fun h' => hq (Ideal.mul_mem_right _ _ h')
    have hnot : q ∉ supp p₁ := fun hqs => hu₀q (hw q hqs hu₀w)
    have : ¬ ann y ≤ q.asIdeal := fun hle => hnot ⟨y, hy, hle⟩
    exact (mem_vanish_iff_not_le.mpr this)
  -- the quotient domain
  let Rb := R ⧸ p₁
  have hRbopen : IsOpen (regularLocus Rb) :=
    isOpen_regularLocus_of_isDomain n Rb (hlc.quotient p₁) (dimLE_quotient hdim p₁)
  let ψ := PrimeSpectrum.comap (Ideal.Quotient.mk p₁)
  have hψ := PrimeSpectrum.isClosedEmbedding_comap_of_surjective Rb (Ideal.Quotient.mk p₁)
    Ideal.Quotient.mk_surjective
  obtain ⟨W, hWo, hW⟩ := hψ.isInducing.isOpen_iff.mp hRbopen
  have key : ∀ Q : PrimeSpectrum Rb, h ∉ (ψ Q).asIdeal → (ψ Q ∈ regularLocus R ↔ Q ∈ regularLocus Rb) := by
    intro Q hQ
    have : IsLocalization.AtPrime (Localization.AtPrime Q.asIdeal) (ψ Q).asIdeal :=
      isLocalization_quotient p₁ Q.asIdeal (hD2 (ψ Q) hQ)
    have e := TauCeti.Excellence.mem_regularLocus_iff_of_isLocalization (p := ψ Q)
      (Localization.AtPrime Q.asIdeal)
    rw [regularLocus_eq_tauCeti R]
    exact e
  have hrange : ∀ q : PrimeSpectrum R, p₁ ≤ q.asIdeal → ∃ Q, ψ Q = q := by
    intro q hq
    have : q ∈ Set.range ψ := by
      rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker]
      exact hq
    exact this
  refine ⟨(PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ∩ W, ?_,
    (PrimeSpectrum.basicOpen h).isOpen.inter hWo, ⟨hhp, ?_⟩⟩
  · rintro q ⟨hqh, hqW⟩
    obtain ⟨Q, rfl⟩ := hrange q (hD1 q hqh)
    exact (key Q hqh).mpr (by rw [← hW]; exact hqW)
  · obtain ⟨P, rfl⟩ := hrange p hp₁p
    have : P ∈ ψ ⁻¹' W := by rw [hW]; exact (key P hhp).mp hp
    exact this

/-! ### Catenary rings -/

theorem exists_series_head {α : Type*} [PartialOrder α] (s : LTSeries α) {a : α} (ha : a ≤ s.head) :
    ∃ t : LTSeries α, t.head = a ∧ t.last = s.last ∧ s.length ≤ t.length := by
  rcases ha.lt_or_eq with h | h
  · refine ⟨s.cons a h, by simp, by simp, ?_⟩
    have : (s.cons a h).length = 0 + s.length + 1 := rfl
    omega
  · exact ⟨s, h.symm, rfl, le_rfl⟩

theorem exists_series_last {α : Type*} [PartialOrder α] (s : LTSeries α) {b : α} (hb : s.last ≤ b) :
    ∃ t : LTSeries α, t.head = s.head ∧ t.last = b ∧ s.length ≤ t.length := by
  rcases hb.lt_or_eq with h | h
  · refine ⟨s.snoc b h, by simp, by simp, ?_⟩
    have : (s.snoc b h).length = s.length + 1 := rfl
    omega
  · exact ⟨s, rfl, h, le_rfl⟩

/-- A catenary linearly compact ring has finite Krull dimension. -/
theorem exists_dimLE_of_catenary (hlc : IsLinearlyCompact R R)
    (hcat : IsCatenaryOrder (PrimeSpectrum R)) : ∃ n, DimLE R n := by
  classical
  have hcat' := isCatenaryOrder_iff_isCatenary.mp hcat
  choose N hN using hcat'.exists_length_le
  have hmin : {p : PrimeSpectrum R | p.asIdeal ∈ minimalPrimes R}.Finite :=
    (finite_minimalPrimes hlc ⊥).preimage fun a _ b _ h => PrimeSpectrum.ext h
  have hmax : {p : PrimeSpectrum R | p.asIdeal.IsMaximal}.Finite :=
    (finite_setOf_isMaximal_of_isLinearlyCompact hlc).preimage fun a _ b _ h => PrimeSpectrum.ext h
  refine ⟨(hmin.toFinset ×ˢ hmax.toFinset).sup fun ab => N ab.1 ab.2, fun s => ?_⟩
  obtain ⟨P, hP, hPs⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal R) ≤ s.head.asIdeal from bot_le)
  obtain ⟨M, hM, hsM⟩ := Ideal.exists_le_maximal s.last.asIdeal s.last.isPrime.ne_top
  let a : PrimeSpectrum R := ⟨P, hP.1.1⟩
  let b : PrimeSpectrum R := ⟨M, Ideal.IsMaximal.isPrime hM⟩
  obtain ⟨t, hta, htl, hlen⟩ := exists_series_head s (a := a) hPs
  obtain ⟨t', hta', htl', hlen'⟩ := exists_series_last t (b := b) (htl ▸ hsM)
  have := hN a b t' (hta'.trans hta) htl'
  refine hlen.trans (hlen'.trans (this.trans ?_))
  exact Finset.le_sup (f := fun ab : PrimeSpectrum R × PrimeSpectrum R => N ab.1 ab.2) (b := (a, b))
    (Finset.mem_product.mpr ⟨hmin.mem_toFinset.mpr
      (show a ∈ {p : PrimeSpectrum R | p.asIdeal ∈ minimalPrimes R} from hP),
      hmax.mem_toFinset.mpr (show b ∈ {p : PrimeSpectrum R | p.asIdeal.IsMaximal} from hM)⟩)

/-- **Catenary linearly compact rings are J-1.** -/
theorem isOpen_regularLocus_of_catenary (hlc : IsLinearlyCompact R R)
    (hcat : IsCatenaryOrder (PrimeSpectrum R)) : IsOpen (regularLocus R) := by
  obtain ⟨n, hn⟩ := exists_dimLE_of_catenary hlc hcat
  exact isOpen_regularLocus hlc hn

end MaximalRing

end DartLean
