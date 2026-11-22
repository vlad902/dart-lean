module

public import DartLean.Slop.RingProperties.P_130.KrullPolynomial

/-!
# Krull domains from a finite-character family of discrete valuations

A domain `A` carrying a family `v : ι → A → ℕ` of (additive, `ℕ`-valued on nonzero elements)
valuations such that

* each `v i` is multiplicative and satisfies the ultrametric inequality,
* every nonzero `a` has `v i a ≠ 0` for only finitely many `i` (finite character),
* `b ∣ a` as soon as `v i b ≤ v i a` for every `i` (the family *defines* `A`),

is a Krull domain in the sense of `IsKrullDomainPred` (height-one localizations are DVRs, `A` is
their intersection, finite character).  This is the classical equivalence between the "defining
family of DVRs" and the "height-one primes" descriptions of Krull domains (Bourbaki, *Commutative
Algebra* Ch. VII §1 no. 3–4; Matsumura, *Commutative Ring Theory*, Thm. 12.3; Fossum, *The Divisor
Class Group of a Krull Domain*, §1).  No approximation theorem is needed: the key step
(`isDiscreteValuationRing_of_not_memAt`) shows that at a prime `p` which is minimal among the
centers where a given fraction fails to be integral, the maximal ideal of `A_p` is principal, via
a minimal-counterexample argument.

Everything is phrased in terms of pairs `a, b ∈ A` (the fraction `a / b`), so the valuations never
need to be extended to the fraction field.
-/

@[expose] public section

universe u

namespace DartLean

namespace KrullFam

variable {A : Type u} [CommRing A] [IsDomain A] {ι : Type*}

/-- A finite-character family of `ℕ`-valued valuations defining `A` (see the module docstring).
Values at `0` are irrelevant and never used. -/
structure IsKrullFamily (v : ι → A → ℕ) : Prop where
  v_mul : ∀ i {a b : A}, a ≠ 0 → b ≠ 0 → v i (a * b) = v i a + v i b
  v_add : ∀ i {a b : A}, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v i a) (v i b) ≤ v i (a + b)
  finite : ∀ {a : A}, a ≠ 0 → {i | v i a ≠ 0}.Finite
  dvd : ∀ {a b : A}, a ≠ 0 → b ≠ 0 → (∀ i, v i b ≤ v i a) → b ∣ a

variable {v : ι → A → ℕ} (hv : IsKrullFamily v)
include hv

theorem IsKrullFamily.v_one (i : ι) : v i 1 = 0 := by
  have := hv.v_mul i (one_ne_zero (α := A)) one_ne_zero
  simp only [mul_one] at this
  omega

theorem IsKrullFamily.v_pow (i : ι) {a : A} (ha : a ≠ 0) (n : ℕ) : v i (a ^ n) = n * v i a := by
  induction n with
  | zero => simp [hv.v_one]
  | succ n ih =>
    rw [pow_succ, hv.v_mul i (pow_ne_zero _ ha) ha, ih]
    ring

omit [IsDomain A] in
theorem IsKrullFamily.le_v_mul_left (i : ι) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    v i a ≤ v i (a * b) := by
  rw [hv.v_mul i ha hb]; omega

omit [IsDomain A] in
theorem IsKrullFamily.le_v_mul_right (i : ι) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    v i b ≤ v i (a * b) := by
  rw [hv.v_mul i ha hb]; omega

omit hv in
/-- The center of `v i`: the prime ideal `{a | a = 0 ∨ 0 < v i a}`. -/
def center (hv : IsKrullFamily v) (i : ι) : Ideal A where
  carrier := {a | a = 0 ∨ 0 < v i a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    by_cases hab : a + b = 0
    · exact Or.inl hab
    refine Or.inr ?_
    have ha' := ha.resolve_left ha0
    have hb' := hb.resolve_left hb0
    have := hv.v_add i ha0 hb0 hab
    exact lt_of_lt_of_le (lt_min ha' hb') this
  smul_mem' := by
    intro c a ha
    by_cases ha0 : a = 0
    · subst ha0; simp
    by_cases hc0 : c = 0
    · subst hc0; simp
    refine Or.inr ?_
    have ha' := ha.resolve_left ha0
    change 0 < v i (c * a)
    rw [hv.v_mul i hc0 ha0]; omega

omit [IsDomain A] in
theorem mem_center_iff {i : ι} {a : A} (ha : a ≠ 0) : a ∈ center hv i ↔ 0 < v i a := by
  change a = 0 ∨ 0 < v i a ↔ _
  simp [ha]

omit [IsDomain A] in
theorem v_eq_zero_of_notMem {i : ι} {a : A} (ha : a ∉ center hv i) : v i a = 0 := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ (center hv i).zero_mem)
  rw [mem_center_iff hv ha0] at ha
  omega

instance center_isPrime (i : ι) : (center hv i).IsPrime where
  ne_top' := by
    intro h
    have : (1 : A) ∈ center hv i := h ▸ Submodule.mem_top
    rw [mem_center_iff hv one_ne_zero, hv.v_one] at this
    exact lt_irrefl _ this
  mem_or_mem' := by
    intro a b hab
    by_cases ha0 : a = 0
    · exact Or.inl (ha0 ▸ (center hv i).zero_mem)
    by_cases hb0 : b = 0
    · exact Or.inr (hb0 ▸ (center hv i).zero_mem)
    rw [mem_center_iff hv (mul_ne_zero ha0 hb0), hv.v_mul i ha0 hb0] at hab
    rw [mem_center_iff hv ha0, mem_center_iff hv hb0]
    omega

omit [IsDomain A] in
/-- If `v i a ≠ 0` for a nonzero `a` then `a` lies in the center. -/
theorem mem_center_of_v_ne_zero {i : ι} {a : A} (h : v i a ≠ 0) : a ∈ center hv i := by
  by_cases ha : a = 0
  · exact ha ▸ (center hv i).zero_mem
  rw [mem_center_iff hv ha]; omega

omit [IsDomain A] in
theorem v_eq_zero_of_notMem_le {p : Ideal A} {i : ι} (hi : center hv i ≤ p) {s : A} (hs : s ∉ p) :
    v i s = 0 :=
  v_eq_zero_of_notMem hv fun h ↦ hs (hi h)

/-! ### Local-global: `a / b ∈ A_p` iff `v i b ≤ v i a` at every center inside `p` -/

/-- If `v i b ≤ v i a` at every `i` whose center lies in the prime `p`, then
`a / b ∈ A_p`, i.e. `b ∣ a * s` for some `s ∉ p`. -/
theorem exists_dvd_mul_of_le (p : Ideal A) [hp : p.IsPrime] {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ i, center hv i ≤ p → v i b ≤ v i a) : ∃ s ∉ p, b ∣ a * s := by
  classical
  set F := (hv.finite hb).toFinset with hF
  have hex : ∀ i, ¬ center hv i ≤ p → ∃ x ∈ center hv i, x ∉ p := fun i hi ↦
    IsConcreteLE.not_le_iff_exists.mp hi
  let t : ι → A := fun i ↦ if hi : ¬ center hv i ≤ p then (hex i hi).choose else 1
  have ht_notMem : ∀ i, t i ∉ p := by
    intro i
    by_cases hi : ¬ center hv i ≤ p
    · simp only [t, hi]; exact (hex i hi).choose_spec.2
    · simp only [t, hi, dite_false]; exact fun h ↦ hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have ht0 : ∀ i, t i ≠ 0 := fun i h ↦ ht_notMem i (h ▸ p.zero_mem)
  set s := ∏ i ∈ F, t i ^ v i b with hs
  have hs_notMem : s ∉ p := by
    rw [hs]
    intro hmem
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact ht_notMem i (hp.mem_of_pow_mem _ hi)
  have hs0 : s ≠ 0 := fun h ↦ hs_notMem (h ▸ p.zero_mem)
  refine ⟨s, hs_notMem, hv.dvd (mul_ne_zero ha hs0) hb fun j ↦ ?_⟩
  by_cases hj : v j b ≤ v j a
  · exact hj.trans (hv.le_v_mul_left j ha hs0)
  have hjc : ¬ center hv j ≤ p := fun hc ↦ hj (h j hc)
  have hjF : j ∈ F := by rw [hF, Set.Finite.mem_toFinset]; simp only [Set.mem_ofPred_eq]; omega
  have htj : t j ∈ center hv j := by
    simp only [t, hjc, not_false_eq_true, dite_true]; exact (hex j hjc).choose_spec.1
  have hvt : 1 ≤ v j (t j) := (mem_center_iff hv (ht0 j)).mp htj
  have hsplit : s = t j ^ v j b * ∏ i ∈ F.erase j, t i ^ v i b := by
    rw [hs, Finset.mul_prod_erase F (fun i ↦ t i ^ v i b) hjF]
  have hrest0 : ∏ i ∈ F.erase j, t i ^ v i b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ht0 i)
  have h1 : v j (t j ^ v j b) ≤ v j s := by
    rw [hsplit]; exact hv.le_v_mul_left j (pow_ne_zero _ (ht0 j)) hrest0
  rw [hv.v_pow j (ht0 j)] at h1
  have h2 : v j b ≤ v j b * v j (t j) := Nat.le_mul_of_pos_right _ hvt
  rw [hv.v_mul j ha hs0]
  omega

/-- Converse of `exists_dvd_mul_of_le` at a single center. -/
theorem le_of_dvd_mul {p : Ideal A} {a b s : A} (ha : a ≠ 0) (hs : s ∉ p) (hd : b ∣ a * s)
    {i : ι} (hi : center hv i ≤ p) : v i b ≤ v i a := by
  obtain ⟨e, he⟩ := hd
  have hs0 : s ≠ 0 := fun h ↦ hs (h ▸ p.zero_mem)
  have has : a * s ≠ 0 := mul_ne_zero ha hs0
  have hb : b ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact has he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact has he
  have := congrArg (v i) he
  rw [hv.v_mul i ha hs0, hv.v_mul i hb he0, v_eq_zero_of_notMem_le hv hi hs] at this
  omega

omit hv [IsDomain A] in
theorem one_notMem_of_isPrime (p : Ideal A) [hp : p.IsPrime] : (1 : A) ∉ p :=
  fun h ↦ hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)

omit hv in
/-- A prime strictly below a height-one prime of a domain is `⊥`. -/
theorem eq_bot_of_lt_of_height_eq_one {P q : Ideal A} [P.IsPrime] [q.IsPrime]
    (hht : q.height = 1) (h : P < q) : P = ⊥ := by
  have := Ideal.height_add_one_le_of_lt_of_isPrime h
  rw [hht] at this
  have h0 : P.height = 0 := by
    by_contra hne
    have h1 : 1 ≤ P.height := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
    have h2 := (add_le_add h1 (le_refl (1 : ℕ∞))).trans this
    norm_num at h2
  exact Ideal.height_eq_zero_iff_eq_bot.mp h0

/-! ### The key step: a principal maximal ideal at a minimal "bad" center -/

/-- **Minimal counterexample.**  Starting from `a / b ∉ A_p`, replace `a` by a multiple `a'` with
`a' / b ∉ A_p` but `a' m / b ∈ A_p` for every `m ∈ p`, minimizing the total defect
`∑ (v i b - v i a')` over the centers inside `p`. -/
theorem exists_extremal (p : Ideal A) [hp : p.IsPrime] {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (hnot : ¬ ∃ s ∉ p, b ∣ a * s) (hlt : ∀ i, center hv i < p → v i b ≤ v i a) :
    ∃ a' : A, a' ≠ 0 ∧ (¬ ∃ s ∉ p, b ∣ a' * s) ∧ (∀ i, center hv i < p → v i b ≤ v i a') ∧
      ∀ m ∈ p, ∃ s ∉ p, b ∣ a' * m * s := by
  classical
  set F := (hv.finite hb).toFinset with hF
  set φ : A → ℕ := fun x ↦ ∑ i ∈ F.filter (fun i ↦ center hv i ≤ p), (v i b - v i x) with hφdef
  set T : Set A := {x | x ≠ 0 ∧ (¬ ∃ s ∉ p, b ∣ x * s) ∧ ∀ i, center hv i < p → v i b ≤ v i x}
    with hT
  have hne : ∃ n, ∃ x ∈ T, φ x = n := ⟨_, a, ⟨ha, hnot, hlt⟩, rfl⟩
  obtain ⟨a', ⟨ha', hnot', hlt'⟩, hφ⟩ := Nat.find_spec hne
  refine ⟨a', ha', hnot', hlt', fun m hm ↦ ?_⟩
  by_contra H
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact H ⟨1, one_notMem_of_isPrime p, ⟨0, by simp⟩⟩
  have hTm : a' * m ∈ T := ⟨mul_ne_zero ha' hm0, H, fun i hi ↦
    (hlt' i hi).trans (hv.le_v_mul_left i ha' hm0)⟩
  obtain ⟨j, hjc, hj⟩ : ∃ j, center hv j ≤ p ∧ v j (a' * m) < v j b := by
    by_contra H'
    push Not at H'
    exact H (exists_dvd_mul_of_le hv p (mul_ne_zero ha' hm0) hb H')
  have hjeq : center hv j = p := by
    by_contra hne'
    have := (hlt' j (lt_of_le_of_ne hjc hne')).trans (hv.le_v_mul_left j ha' hm0)
    omega
  have hvm : 0 < v j m := (mem_center_iff hv hm0).mp (hjeq ▸ hm)
  have hlt2 : φ (a' * m) < φ a' := by
    apply Finset.sum_lt_sum
    · intro i _
      have := hv.le_v_mul_left i ha' hm0
      omega
    · refine ⟨j, Finset.mem_filter.mpr ⟨?_, hjc⟩, ?_⟩
      · rw [hF, Set.Finite.mem_toFinset]
        change v j b ≠ 0
        omega
      · rw [hv.v_mul j ha' hm0] at hj ⊢
        omega
  have := Nat.find_min' hne ⟨a' * m, hTm, rfl⟩
  omega

/-- **Case analysis at the extremal numerator.**  Some `a' m / b` (with `m ∈ p`) is a *unit* of
`A_p`: otherwise `(a'/b)^k m ∈ p A_p` for all `k`, forcing `v i b ≤ v i a'` at every center inside
`p`, whence `a' / b ∈ A_p` by `exists_dvd_mul_of_le`. -/
theorem exists_unit_of_extremal (p : Ideal A) [hp : p.IsPrime] (hp0 : p ≠ ⊥) {a' b : A}
    (ha' : a' ≠ 0) (hb : b ≠ 0) (hnot : ¬ ∃ s ∉ p, b ∣ a' * s)
    (hall : ∀ m ∈ p, ∃ s ∉ p, b ∣ a' * m * s) :
    ∃ m ∈ p, ∃ s ∉ p, ∃ e ∉ p, a' * m * s = b * e := by
  by_contra H
  push Not at H
  obtain ⟨m0, hm0, hm00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have key : ∀ k : ℕ, ∃ s ∉ p, ∃ e ∈ p, a' ^ k * m0 * s = b ^ k * e := by
    intro k
    induction k with
    | zero => exact ⟨1, one_notMem_of_isPrime p, m0, hm0, by ring⟩
    | succ k ih =>
      obtain ⟨s, hs, e, he, heq⟩ := ih
      obtain ⟨s', hs', e', he'⟩ := hall e he
      refine ⟨s * s', fun h ↦ (hp.mem_or_mem h).elim hs hs', e', by_contra fun hc ↦ H e he s' hs' e' hc he', ?_⟩
      calc a' ^ (k + 1) * m0 * (s * s') = a' * (a' ^ k * m0 * s) * s' := by ring
        _ = b ^ k * (a' * e * s') := by rw [heq]; ring
        _ = b ^ (k + 1) * e' := by rw [he']; ring
  apply hnot
  refine exists_dvd_mul_of_le hv p ha' hb fun i hi ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs, e, -, heq⟩ := key (v i m0 + 1)
  have hs0 : s ≠ 0 := fun h ↦ hs (h ▸ p.zero_mem)
  have h1 : a' ^ (v i m0 + 1) * m0 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha') hm00
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at heq
    exact mul_ne_zero h1 hs0 heq
  have hveq := congrArg (v i) heq
  rw [hv.v_mul i h1 hs0, hv.v_mul i (pow_ne_zero _ ha') hm00, hv.v_pow i ha',
    hv.v_mul i (pow_ne_zero _ hb) he0, hv.v_pow i hb, v_eq_zero_of_notMem_le hv hi hs] at hveq
  have : (v i m0 + 1) * (v i a' + 1) ≤ (v i m0 + 1) * v i b := Nat.mul_le_mul_left _ hlt
  rw [Nat.mul_succ] at this
  omega

/-- **The DVR.**  Given `a' m0 s0 = b e0` with `m0 ∈ p` and `s0, e0 ∉ p`, and `a' m / b ∈ A_p` for
all `m ∈ p`, the element `t = m0 s0 / e0` generates the maximal ideal of `A_p`; a center equal to
`p` bounds the powers of `t` dividing any nonzero element, so `A_p` is a DVR. -/
theorem isDiscreteValuationRing_of_generator (p : Ideal A) [hp : p.IsPrime] {a' b m0 s0 e0 : A}
    (hb : b ≠ 0) (hall : ∀ m ∈ p, ∃ s ∉ p, b ∣ a' * m * s) (hm0 : m0 ∈ p)
    (hs0 : s0 ∉ p) (he0 : e0 ∉ p) (heq : a' * m0 * s0 = b * e0) {i : ι}
    (hi : center hv i = p) : IsDiscreteValuationRing (Localization.AtPrime p) := by
  set R := Localization.AtPrime p
  have hne : ∀ {x : A}, x ∉ p → x ≠ 0 := fun hx h ↦ hx (h ▸ p.zero_mem)
  have hm00 : m0 ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_mul] at heq
    exact mul_ne_zero hb (hne he0) heq.symm
  let t : R := IsLocalization.mk' R (m0 * s0) (⟨e0, he0⟩ : p.primeCompl)
  have hinj : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  have ht_max : t ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.mk'_mem_maximal_iff R p _ _).mpr (p.mul_mem_right _ hm0)
  have hmax : ∀ y ∈ IsLocalRing.maximalIdeal R, t ∣ y := by
    intro y hy
    obtain ⟨⟨m, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
    have hm : m ∈ p := (IsLocalization.AtPrime.mk'_mem_maximal_iff R p _ _).mp hy
    obtain ⟨s1, hs1, e1, he1⟩ := hall m hm
    refine ⟨IsLocalization.mk' R e1 ((⟨s1, hs1⟩ : p.primeCompl) * ⟨s, hs⟩), ?_⟩
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Submonoid.coe_mul]
    apply mul_left_cancel₀ hb
    linear_combination (-(s * m * s1)) * heq + (s * m0 * s0) * he1
  have hbound : ∀ (y0 : A) (sy : p.primeCompl), y0 ≠ 0 → ∀ n : ℕ,
      t ^ n ∣ IsLocalization.mk' R y0 sy → n ≤ v i y0 := by
    intro y0 sy hy0 n ⟨w, hw⟩
    obtain ⟨⟨w0, sw⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl w
    rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq] at hw
    have hw' := hinj hw
    set u : p.primeCompl := (⟨e0, he0⟩ : p.primeCompl) ^ n * sw
    have hu : (u : A) ∉ p := u.property
    have hsy : (sy : A) ∉ p := sy.property
    have hl0 : (u : A) * y0 ≠ 0 := mul_ne_zero (hne hu) hy0
    have hw00 : w0 ≠ 0 := by
      rintro rfl
      rw [mul_zero, mul_zero] at hw'
      exact hl0 hw'
    have hms : m0 * s0 ≠ 0 := mul_ne_zero hm00 (hne hs0)
    have hveq := congrArg (v i) hw'
    rw [hv.v_mul i (hne hu) hy0, hv.v_mul i (hne hsy) (mul_ne_zero (pow_ne_zero _ hms) hw00),
      hv.v_mul i (pow_ne_zero _ hms) hw00, hv.v_pow i hms, hv.v_mul i hm00 (hne hs0),
      v_eq_zero_of_notMem_le hv hi.le hu, v_eq_zero_of_notMem_le hv hi.le hsy] at hveq
    have hvm : 0 < v i m0 := (mem_center_iff hv hm00).mp (hi ▸ hm0)
    have : n ≤ n * (v i m0 + v i s0) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hunit_or : ∀ y : R, ¬ IsUnit y → t ∣ y := fun y hy ↦
    hmax y ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hy))
  have hfact : ∀ B : ℕ, ∀ y : R, y ≠ 0 → (∀ n, t ^ n ∣ y → n ≤ B) →
      ∃ n, Associated (t ^ n) y := by
    intro B
    induction B with
    | zero =>
      intro y hy hB
      by_cases hu : IsUnit y
      · exact ⟨0, by rw [pow_zero]; exact (associated_one_iff_isUnit.mpr hu).symm⟩
      · have := hB 1 (by rw [pow_one]; exact hunit_or y hu)
        omega
    | succ B ih =>
      intro y hy hB
      by_cases hu : IsUnit y
      · exact ⟨0, by rw [pow_zero]; exact (associated_one_iff_isUnit.mpr hu).symm⟩
      · obtain ⟨y', rfl⟩ := hunit_or y hu
        have hy' : y' ≠ 0 := right_ne_zero_of_mul hy
        obtain ⟨n, hn⟩ := ih y' hy' fun n hn ↦ by
          have := hB (n + 1) (by rw [pow_succ']; exact mul_dvd_mul_left t hn)
          omega
        exact ⟨n + 1, by rw [pow_succ']; exact hn.mul_left t⟩
  have ht0 : t ≠ 0 := by
    intro h
    rw [IsLocalization.mk'_eq_zero_iff] at h
    obtain ⟨⟨c, hc⟩, hc'⟩ := h
    exact mul_ne_zero (hne hc) (mul_ne_zero hm00 (hne hs0)) hc'
  have htnu : ¬ IsUnit t := mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp ht_max)
  have hirr : Irreducible t := by
    refine ⟨htnu, fun {x y} hxy ↦ ?_⟩
    by_contra H
    push Not at H
    obtain ⟨x', rfl⟩ := hunit_or x H.1
    obtain ⟨y', rfl⟩ := hunit_or y H.2
    have h0 : t * (1 - t * x' * y') = 0 := by linear_combination hxy
    rcases mul_eq_zero.mp h0 with h | h
    · exact ht0 h
    · exact htnu (isUnit_iff_exists_inv.mpr ⟨x' * y', by linear_combination -h⟩)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨t, hirr, fun {y} hy ↦ ?_⟩
  obtain ⟨⟨y0, sy⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  have hy0 : y0 ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  exact hfact (v i y0) _ hy (hbound y0 sy hy0)

/-- If `a / b ∉ A_p` for a nonzero prime `p`, but `v i b ≤ v i a` at every center
strictly inside `p`, then `A_p` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_not_memAt (p : Ideal A) [hp : p.IsPrime] (hp0 : p ≠ ⊥)
    {a b : A} (hb : b ≠ 0) (hnot : ¬ ∃ s ∉ p, b ∣ a * s)
    (hlt : ∀ i, center hv i < p → v i b ≤ v i a) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hnot ⟨1, one_notMem_of_isPrime p, dvd_zero _ |>.trans (by simp)⟩
  obtain ⟨a', ha', hnot', hlt', hall⟩ := exists_extremal hv p ha hb hnot hlt
  obtain ⟨m0, hm0, s0, hs0, e0, he0, heq⟩ := exists_unit_of_extremal hv p hp0 ha' hb hnot' hall
  obtain ⟨i, hic, hi⟩ : ∃ i, center hv i ≤ p ∧ v i a' < v i b := by
    by_contra H
    push Not at H
    exact hnot' (exists_dvd_mul_of_le hv p ha' hb H)
  have hieq : center hv i = p := by
    by_contra hne
    have := hlt' i (lt_of_le_of_ne hic hne)
    omega
  exact isDiscreteValuationRing_of_generator hv p hb hall hm0 hs0 he0 heq hieq

/-! ### The three Krull conditions -/

/-- **A domain with a finite-character defining family of discrete valuations is a Krull
domain** (in the height-one-primes sense of `IsKrullDomainPred`). -/
theorem isKrullDomainPred : IsKrullDomainPred A := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) height-one localizations are DVRs
    intro q hq hht
    have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hht
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
    refine isDiscreteValuationRing_of_not_memAt hv q hq0 (a := 1) hc0 ?_ ?_
    · rintro ⟨s, hs, hd⟩
      rw [one_mul] at hd
      exact hs (q.mem_of_dvd hd hc)
    · intro i hi
      have hbot : center hv i = ⊥ := eq_bot_of_lt_of_height_eq_one hht hi
      have hcn : c ∉ center hv i := by rw [hbot]; exact hc0
      rw [v_eq_zero_of_notMem hv hcn]
      exact Nat.zero_le _
  · -- (2) `A` is the intersection of its height-one localizations
    intro x hx
    obtain ⟨⟨a, ⟨b, hbmem⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have hb : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
    have hx' : ∀ q : Ideal A, q.IsPrime → q.height = 1 → ∃ s ∉ q, b ∣ a * s := by
      intro q hq hht
      obtain ⟨c, s, hs, hcs⟩ := hx q hq hht
      refine ⟨s, hs, c, IsFractionRing.injective A (FractionRing A) ?_⟩
      have hspec := IsLocalization.mk'_spec (FractionRing A) a ⟨b, hbmem⟩
      rw [map_mul, map_mul, ← hcs, ← hspec]
      ring
    suffices hd : b ∣ a by
      obtain ⟨r, rfl⟩ := hd
      exact ⟨r, (IsLocalization.mk'_mul_cancel_left r ⟨b, hbmem⟩).symm⟩
    by_cases ha : a = 0
    · exact ha ▸ dvd_zero b
    by_contra hnd
    have hbad : {i | v i a < v i b}.Finite := (hv.finite hb).subset fun i hi ↦ by
      change v i b ≠ 0
      change v i a < v i b at hi
      omega
    obtain ⟨i0, hi0⟩ : ∃ i, v i a < v i b := by
      by_contra H
      push Not at H
      exact hnd (hv.dvd ha hb H)
    obtain ⟨i, hi⟩ := hbad.exists_minimalFor (center hv) _ ⟨i0, hi0⟩
    have hvi : v i a < v i b := hi.1
    have hbmem' : b ∈ center hv i := (mem_center_iff hv hb).mpr (by omega)
    have hp0 : center hv i ≠ ⊥ := fun h ↦ hb (by rw [h] at hbmem'; exact hbmem')
    have hnot : ¬ ∃ s ∉ center hv i, b ∣ a * s := fun ⟨s, hs, hd⟩ ↦
      absurd hvi (not_lt.mpr (le_of_dvd_mul hv ha hs hd le_rfl))
    have hlt : ∀ j, center hv j < center hv i → v j b ≤ v j a := fun j hj ↦ by
      by_contra H
      push Not at H
      exact hi.not_lt H hj
    have hdvr := isDiscreteValuationRing_of_not_memAt hv (center hv i) hp0 hb hnot hlt
    exact hnot (hx' _ inferInstance (KrullPoly.height_eq_one_of_isDiscreteValuationRing hdvr))
  · -- (3) finite character
    intro r hr
    refine ((hv.finite hr).image (center hv)).subset ?_
    rintro q ⟨hq, hht, hrq⟩
    obtain ⟨i, hi, hiq⟩ : ∃ i, v i r ≠ 0 ∧ center hv i ≤ q := by
      by_contra H
      push Not at H
      obtain ⟨s, hs, hd⟩ := exists_dvd_mul_of_le hv q (a := 1) one_ne_zero hr fun i hi ↦ by
        by_contra h'
        exact H i (by omega) hi
      rw [one_mul] at hd
      exact hs (q.mem_of_dvd hd hrq)
    refine ⟨i, hi, ?_⟩
    by_contra hne
    have hbot := eq_bot_of_lt_of_height_eq_one hht (lt_of_le_of_ne hiq hne)
    have hri : r ∈ center hv i := mem_center_of_v_ne_zero hv hi
    rw [hbot] at hri
    exact hr hri

end KrullFam

end DartLean
