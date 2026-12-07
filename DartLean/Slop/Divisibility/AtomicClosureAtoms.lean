module

public import Mathlib.Algebra.MvPolynomial.Division

public import DartLean.Slop.Divisibility.AtomicClosure
public import DartLean.Slop.Divisibility.MaximalCommonDivisor
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Atoms, units and maximal common divisors in Roitman's `𝒜(R; S)` and `𝒜^∞(R)`
-/

namespace DartLean
namespace Roitman

open MvPolynomial

section MvPoly

variable {σ : Type*} {A : Type*} [CommRing A] [IsDomain A]

/-- A divisor of a nonzero monomial in a multivariate polynomial ring over a domain is itself a
monomial. -/
theorem exists_eq_monomial_of_dvd_monomial {g : MvPolynomial σ A} {d : σ →₀ ℕ} {c : A}
    (hc : c ≠ 0) (h : g ∣ monomial d c) :
    ∃ (e : σ →₀ ℕ) (a : A), e ≤ d ∧ g = monomial e a := by
  have hmon : (monomial d c : MvPolynomial σ A) = monomial d 1 * C c := by
    rw [mul_comm, C_mul_monomial, mul_one]
  rw [hmon, dvd_monomial_mul_iff_exists] at h
  obtain ⟨m, r, hmd, ⟨t, ht⟩, rfl⟩ := h
  have hCc : (C c : MvPolynomial σ A) ≠ 0 := fun hz ↦ hc (by simpa using hz)
  have hr0 : r ≠ 0 := by rintro rfl; exact hCc (by rw [ht, zero_mul])
  have ht0 : t ≠ 0 := by rintro rfl; exact hCc (by rw [ht, mul_zero])
  have hdeg : r.totalDegree = 0 := by
    have := congrArg MvPolynomial.totalDegree ht
    rw [totalDegree_C, totalDegree_mul_of_isDomain hr0 ht0] at this
    omega
  rw [totalDegree_eq_zero_iff_eq_C] at hdeg
  obtain ⟨a, rfl⟩ : ∃ a, r = C a := ⟨_, hdeg⟩
  exact ⟨m, a, hmd, by rw [mul_comm, C_mul_monomial, mul_one]⟩

/-- **Monomial factorization**: if a product of two multivariate polynomials over a domain is a
nonzero monomial, then both factors are monomials, with matching exponents and coefficients. -/
theorem eq_monomial_of_mul_eq_monomial {g₁ g₂ : MvPolynomial σ A} {d : σ →₀ ℕ} {c : A}
    (hc : c ≠ 0) (h : g₁ * g₂ = monomial d c) :
    ∃ (e₁ e₂ : σ →₀ ℕ) (a₁ a₂ : A),
      e₁ + e₂ = d ∧ a₁ * a₂ = c ∧ g₁ = monomial e₁ a₁ ∧ g₂ = monomial e₂ a₂ := by
  obtain ⟨e₁, a₁, -, h₁⟩ := exists_eq_monomial_of_dvd_monomial hc ⟨g₂, h.symm⟩
  obtain ⟨e₂, a₂, -, h₂⟩ := exists_eq_monomial_of_dvd_monomial (g := g₂) hc
    ⟨g₁, by rw [← h]; ring⟩
  rw [h₁, h₂, monomial_mul_monomial] at h
  rcases monomial_eq_monomial_iff .. |>.mp h with ⟨he, ha⟩ | ha
  · exact ⟨e₁, e₂, a₁, a₂, he, ha, h₁, h₂⟩
  · exact absurd ha.2 hc

end MvPoly


/-! ## The normal form of `𝒜(R; S)`

Roitman's Remark 2.1 (p. 190), in the many-variable form needed for `𝒜(R; S)`: writing an
element of `𝒜(R; S)` as a Laurent polynomial `∑_m c_m X^m` in the `X_s`, membership is exactly
the requirement that `∏_{s : m_s < 0} s^{-m_s}` divides `c_m` in `R`.

Only the "⊆" half is proved here (that is all the atom/unit/MCD arguments below need), and it is
packaged without ever naming a multivariate Laurent ring: an element `f` is in normal form if
`f * X^d` is a genuine polynomial `g` whose coefficient at `e` is divisible by
`∏_s s^(d s - e s)` (truncated subtraction). -/

section StepNF

variable (R : Type u) [CommRing R] [IsDomain R] (S : Set R)

/-- The monomial `X^d = ∏_s X_s^{d s}` in the ambient field `K = Frac (R[X_s : s ∈ S])`. -/
noncomputable def monGen (d : S →₀ ℕ) : StepFrac R S :=
  algebraMap (StepPoly R S) (StepFrac R S) (monomial d 1)

omit [IsDomain R] in
@[simp] theorem monGen_zero : monGen R S 0 = 1 := by
  simp [monGen]

omit [IsDomain R] in
theorem monGen_add (d₁ d₂ : S →₀ ℕ) :
    monGen R S (d₁ + d₂) = monGen R S d₁ * monGen R S d₂ := by
  rw [monGen, monGen, monGen, ← map_mul, monomial_mul_monomial, mul_one]

omit [IsDomain R] in
theorem monGen_single_one (s : S) : monGen R S (Finsupp.single s 1) = xGen R S s := by
  rw [monGen, xGen, ← X_pow_eq_monomial, pow_one]

theorem monGen_ne_zero (d : S →₀ ℕ) : monGen R S d ≠ 0 := by
  rw [monGen, Ne, map_eq_zero_iff _ (IsFractionRing.injective (StepPoly R S) (StepFrac R S))]
  simp

/-- The divisibility constraint of Roitman's Remark 2.1, as a product over a finite set `F` of
"denominator" variables. -/
noncomputable def nfCoef (F : Finset S) (d e : S →₀ ℕ) : R := ∏ s ∈ F, (s : R) ^ (d s - e s)

omit [IsDomain R] in
theorem nfCoef_mono {F F' : Finset S} (hFF : F ⊆ F') {d : S →₀ ℕ} (hd : d.support ⊆ F)
    (e : S →₀ ℕ) : nfCoef R S F' d e = nfCoef R S F d e := by
  refine (Finset.prod_subset hFF ?_).symm
  intro x _ hx
  have : d x = 0 := by
    by_contra h
    exact hx (hd (Finsupp.mem_support_iff.mpr h))
  simp [this]


theorem support_subset_support_add {α : Type*} (d₁ d₂ : α →₀ ℕ) :
    d₁.support ⊆ (d₁ + d₂).support := by
  intro x hx
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at *
  omega

omit [IsDomain R] in
theorem nfCoef_add_sub {F : Finset S} {d₁ d₂ e : S →₀ ℕ} (h : d₂ ≤ e) :
    nfCoef R S F (d₁ + d₂) e = nfCoef R S F d₁ (e - d₂) := by
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hs := Finsupp.le_def.mp h s
  have : (d₁ + d₂) s - e s = d₁ s - (e - d₂) s := by
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
  rw [this]

omit [IsDomain R] in
theorem nfCoef_add_dvd (F : Finset S) (d₁ d₂ e₁ e₂ : S →₀ ℕ) :
    nfCoef R S F (d₁ + d₂) (e₁ + e₂) ∣ nfCoef R S F d₁ e₁ * nfCoef R S F d₂ e₂ := by
  rw [nfCoef, nfCoef, nfCoef, ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ ↦ ?_
  rw [← pow_add]
  refine pow_dvd_pow _ ?_
  simp only [Finsupp.add_apply]
  omega

/-- Roitman's normal-form predicate for elements of the ambient field of `𝒜(R; S)`. -/
def IsStepNF (f : StepFrac R S) : Prop :=
  ∃ (d : S →₀ ℕ) (g : StepPoly R S),
    f * monGen R S d = algebraMap (StepPoly R S) (StepFrac R S) g ∧
      ∀ F : Finset S, d.support ⊆ F → ∀ e : S →₀ ℕ, nfCoef R S F d e ∣ g.coeff e

variable {R S}

omit [IsDomain R] in
theorem isStepNF_of_poly {f : StepFrac R S} {d : S →₀ ℕ} {g : StepPoly R S}
    (hfg : f * monGen R S d = algebraMap (StepPoly R S) (StepFrac R S) g)
    (h : ∀ F : Finset S, d.support ⊆ F → ∀ e : S →₀ ℕ, nfCoef R S F d e ∣ g.coeff e) :
    IsStepNF R S f := ⟨d, g, hfg, h⟩

/-- **Roitman's Remark 2.1 for `𝒜(R; S)`** (the inclusion that is used below): every element of
`𝒜(R; S)` is in normal form. -/
theorem isStepNF_of_mem {f : StepFrac R S} (hf : f ∈ stepSubring R S) : IsStepNF R S f := by
  classical
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨0, C r, by simp [baseHom, monGen], by intro F _ e; simp [nfCoef]⟩
    · exact ⟨0, X s, by simp [xGen, monGen], by intro F _ e; simp [nfCoef]⟩
    · refine ⟨Finsupp.single s 1, C (s : R), ?_, ?_⟩
      · rw [monGen_single_one, divGen, div_mul_cancel₀ _ (xGen_ne_zero R S s)]
        rfl
      · intro F hF e
        rcases eq_or_ne e 0 with rfl | he
        · have : nfCoef R S F (Finsupp.single s 1) 0 = (s : R) := by
            rw [nfCoef]
            rw [Finset.prod_eq_single s]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hs
              exact absurd (hF (by simp)) hs
          rw [this]
          simp
        · have hz : (C (s : R) : StepPoly R S).coeff e = 0 := by
            simp [coeff_C, Ne.symm he]
          rw [hz]
          exact dvd_zero _
  | one => exact ⟨0, 1, by simp, by intro F _ e; simp [nfCoef]⟩
  | zero => exact ⟨0, 0, by simp, by intro F _ e; simp [nfCoef]⟩
  | neg x hx ih =>
    obtain ⟨d, g, hfg, h⟩ := ih
    exact ⟨d, -g, by rw [neg_mul, hfg, map_neg], by
      intro F hF e; simpa using (h F hF e).neg_right⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨d₁, g₁, h₁, hc₁⟩ := ihx
    obtain ⟨d₂, g₂, h₂, hc₂⟩ := ihy
    refine ⟨d₁ + d₂, g₁ * monomial d₂ 1 + g₂ * monomial d₁ 1, ?_, ?_⟩
    · rw [monGen_add, map_add, map_mul, map_mul, add_mul, ← monGen, ← monGen]
      rw [← mul_assoc, h₁, mul_comm (monGen R S d₁) (monGen R S d₂), ← mul_assoc, h₂]
    · intro F hF e
      have hd₁ : d₁.support ⊆ F := (support_subset_support_add d₁ d₂).trans hF
      have hd₂ : d₂.support ⊆ F := by
        rw [add_comm] at hF; exact (support_subset_support_add d₂ d₁).trans hF
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      refine dvd_add ?_ ?_
      · rw [coeff_mul_monomial']
        split_ifs with hle
        · rw [mul_one, nfCoef_add_sub R S hle]
          exact hc₁ F hd₁ _
        · exact dvd_zero _
      · rw [coeff_mul_monomial']
        split_ifs with hle
        · rw [mul_one, add_comm d₁ d₂, nfCoef_add_sub R S hle]
          exact hc₂ F hd₂ _
        · exact dvd_zero _
  | mul x y hx hy ihx ihy =>
    obtain ⟨d₁, g₁, h₁, hc₁⟩ := ihx
    obtain ⟨d₂, g₂, h₂, hc₂⟩ := ihy
    refine ⟨d₁ + d₂, g₁ * g₂, ?_, ?_⟩
    · rw [monGen_add, map_mul, ← h₁, ← h₂]; ring
    · intro F hF e
      have hd₁ : d₁.support ⊆ F := (support_subset_support_add d₁ d₂).trans hF
      have hd₂ : d₂.support ⊆ F := by
        rw [add_comm] at hF; exact (support_subset_support_add d₂ d₁).trans hF
      rw [MvPolynomial.coeff_mul]
      refine Finset.dvd_sum fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      subst hx
      exact (nfCoef_add_dvd R S F d₁ d₂ x.1 x.2).trans
        (mul_dvd_mul (hc₁ F hd₁ x.1) (hc₂ F hd₂ x.2))

end StepNF

/-! ## Decoding a product in `𝒜(R; S)` -/

section Core

variable {R : Type u} [CommRing R] [IsDomain R] {S : Set R}

theorem eq_baseHom_of_mul_monGen {a : StepFrac R S} {d : S →₀ ℕ} {c : R}
    (h : a * monGen R S d = algebraMap (StepPoly R S) (StepFrac R S) (monomial d c)) :
    a = baseHom R S c := by
  have hmon : (monomial d c : StepPoly R S) = C c * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hmon, map_mul] at h
  exact mul_right_cancel₀ (monGen_ne_zero R S d) h

/-- **The decoding lemma.**  If `a` and `b` lie in `𝒜(R; S)` and their product is the "Laurent
monomial" `c · X^w / X^n`, then each of `a`, `b` is itself such a monomial, with matching
exponents, and the two normal-form divisibility constraints multiply into a constraint on `c`.

This is the single computational input to all of Roitman's Lemma 3.2 used below. -/
theorem exists_monomial_of_mul (F₀ : Finset S) {a b : StepFrac R S} (ha : a ∈ stepSubring R S)
    (hb : b ∈ stepSubring R S) {c : R} (hc : c ≠ 0) {n w : S →₀ ℕ}
    (h : a * b * monGen R S n = algebraMap (StepPoly R S) (StepFrac R S) (monomial w c)) :
    ∃ (d₁ e₁ d₂ e₂ : S →₀ ℕ) (F : Finset S) (c₁ c₂ : R),
      F₀ ⊆ F ∧ d₁.support ⊆ F ∧ d₂.support ⊆ F ∧
      a * monGen R S d₁ = algebraMap (StepPoly R S) (StepFrac R S) (monomial e₁ c₁) ∧
      b * monGen R S d₂ = algebraMap (StepPoly R S) (StepFrac R S) (monomial e₂ c₂) ∧
      e₁ + e₂ + n = w + d₁ + d₂ ∧ c₁ * c₂ = c ∧
      nfCoef R S F d₁ e₁ ∣ c₁ ∧ nfCoef R S F d₂ e₂ ∣ c₂ := by
  classical
  obtain ⟨d₁, g₁, h₁, k₁⟩ := isStepNF_of_mem ha
  obtain ⟨d₂, g₂, h₂, k₂⟩ := isStepNF_of_mem hb
  set F : Finset S := F₀ ∪ (d₁.support ∪ d₂.support) with hF
  have hF₀ : F₀ ⊆ F := Finset.subset_union_left
  have hd₁ : d₁.support ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  have hd₂ : d₂.support ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
  have hinj := IsFractionRing.injective (StepPoly R S) (StepFrac R S)
  have key : g₁ * monomial n 1 * g₂ = monomial (w + d₁ + d₂) c := by
    refine hinj ?_
    have : (algebraMap (StepPoly R S) (StepFrac R S)) (g₁ * monomial n 1 * g₂)
        = (a * b * monGen R S n) * (monGen R S d₁ * monGen R S d₂) := by
      rw [map_mul, map_mul, ← h₁, ← h₂, ← monGen]
      ring
    rw [this, h, ← monGen_add, monGen, ← map_mul, monomial_mul_monomial, mul_one, add_assoc]
  obtain ⟨a₁, e₂, c₁, c₂, hsum, hprod, hg₁n, hg₂⟩ := eq_monomial_of_mul_eq_monomial hc key
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hc (by rw [← hprod, h0, zero_mul])
  obtain ⟨e₁, n₂, c₁', c₂', hsum', hprod', hg₁, hmn⟩ :=
    eq_monomial_of_mul_eq_monomial hc₁ hg₁n
  have hn : n₂ = n ∧ c₂' = 1 := by
    rcases monomial_eq_monomial_iff .. |>.mp hmn.symm with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd h2 one_ne_zero
  obtain ⟨rfl, rfl⟩ := hn
  rw [mul_one] at hprod'
  subst hprod'
  refine ⟨d₁, e₁, d₂, e₂, F, c₁', c₂, hF₀, hd₁, hd₂, ?_, ?_, ?_, hprod, ?_, ?_⟩
  · rw [h₁, hg₁]
  · rw [h₂, hg₂]
  · rw [← hsum, ← hsum']
    abel
  · have := k₁ F hd₁ e₁
    rw [hg₁] at this
    simpa using this
  · have := k₂ F hd₂ e₂
    rw [hg₂] at this
    simpa using this

end Core

/-! ## Roitman's Lemma 3.2: units and atoms of `𝒜(R; S)`

Throughout, `S` is a set of nonzero nonunits of `R` (in the iteration it is `ℛed(R)`). -/

section Lemma32

variable {R : Type u} [CommRing R] [IsDomain R] {S : Set R}

omit [IsDomain R] in
theorem le_of_isUnit_nfCoef (hS : ∀ s : S, ¬ IsUnit (s : R)) {F : Finset S} {d e : S →₀ ℕ}
    (h : IsUnit (nfCoef R S F d e)) {s : S} (hs : s ∈ F) : d s ≤ e s := by
  by_contra hlt
  exact hS s (isUnit_of_dvd_unit
    ((dvd_pow_self (s : R) (n := d s - e s) (by omega)).trans
      (Finset.dvd_prod_of_mem (fun i : S ↦ (i : R) ^ (d i - e i)) hs)) h)

omit [CommRing R] [IsDomain R] in
theorem le_of_forall_mem {d e : S →₀ ℕ} {F : Finset S}
    (hd : d.support ⊆ F) (h : ∀ s ∈ F, d s ≤ e s) : d ≤ e := by
  rw [Finsupp.le_def]
  intro s
  by_cases hs : s ∈ F
  · exact h s hs
  · have : d s = 0 := by
      by_contra h0
      exact hs (hd (Finsupp.mem_support_iff.mpr h0))
    omega

omit [IsDomain R] in
theorem pow_dvd_of_nfCoef {F : Finset S} {d₁ e₁ d₂ e₂ : S →₀ ℕ} {c₁ c₂ c : R}
    (h₁ : nfCoef R S F d₁ e₁ ∣ c₁) (h₂ : nfCoef R S F d₂ e₂ ∣ c₂) (hc : c₁ * c₂ = c)
    {s : S} (hs : s ∈ F) : (s : R) ^ ((d₁ s - e₁ s) + (d₂ s - e₂ s)) ∣ c := by
  rw [← hc, pow_add]
  exact mul_dvd_mul
    ((Finset.dvd_prod_of_mem (fun i : S ↦ (i : R) ^ (d₁ i - e₁ i)) hs).trans h₁)
    ((Finset.dvd_prod_of_mem (fun i : S ↦ (i : R) ^ (d₂ i - e₂ i)) hs).trans h₂)

/-- **Roitman, Lemma 3.2(1)–(2), divisibility form.**  If a product of two elements of `𝒜(R; S)`
lands in `R` and is nonzero, then either both factors already lie in `R`, or some `s ∈ S` divides
the product in `R`. -/
theorem exists_baseHom_of_mul_eq_baseHom {a b : StepFrac R S} (ha : a ∈ stepSubring R S)
    (hb : b ∈ stepSubring R S) {c : R} (hc : c ≠ 0) (hab : a * b = baseHom R S c) :
    (∃ c₁ c₂ : R, c₁ * c₂ = c ∧ a = baseHom R S c₁ ∧ b = baseHom R S c₂) ∨
      (∃ s : S, (s : R) ∣ c) := by
  classical
  have hstart : a * b * monGen R S 0 = algebraMap (StepPoly R S) (StepFrac R S) (monomial 0 c) := by
    rw [monGen_zero, mul_one, hab, monomial_zero']
    rfl
  obtain ⟨d₁, e₁, d₂, e₂, F, c₁, c₂, -, hd₁, hd₂, ha', hb', hsum, hprod, hn₁, hn₂⟩ :=
    exists_monomial_of_mul ∅ ha hb hc hstart
  rw [add_zero, zero_add] at hsum
  by_cases hall : ∀ s ∈ F, d₁ s = e₁ s
  · have h1 : ∀ s, d₁ s = e₁ s := by
      intro s
      by_cases hs : s ∈ F
      · exact hall s hs
      · have hd1 : d₁ s = 0 := by
          by_contra h0
          exact hs (hd₁ (Finsupp.mem_support_iff.mpr h0))
        have hd2 : d₂ s = 0 := by
          by_contra h0
          exact hs (hd₂ (Finsupp.mem_support_iff.mpr h0))
        have := congrArg (fun t ↦ t s) hsum
        simp only [Finsupp.add_apply, hd1, hd2] at this
        omega
    have he₁ : e₁ = d₁ := Finsupp.ext fun s ↦ (h1 s).symm
    have he₂ : e₂ = d₂ := by
      refine Finsupp.ext fun s ↦ ?_
      have := congrArg (fun t ↦ t s) hsum
      simp only [Finsupp.add_apply, ← h1 s] at this
      omega
    subst he₁
    subst he₂
    exact Or.inl ⟨c₁, c₂, hprod, eq_baseHom_of_mul_monGen ha', eq_baseHom_of_mul_monGen hb'⟩
  · push Not at hall
    obtain ⟨s, hsF, hsne⟩ := hall
    refine Or.inr ⟨s, ?_⟩
    have hex : 1 ≤ (d₁ s - e₁ s) + (d₂ s - e₂ s) := by
      have := congrArg (fun t ↦ t s) hsum
      simp only [Finsupp.add_apply] at this
      omega
    exact (dvd_pow_self (s : R) (by omega)).trans
      (dvd_trans (pow_dvd_pow _ hex) (pow_dvd_of_nfCoef hn₁ hn₂ hprod hsF))

/-- **Roitman, Lemma 3.2(2)** (p. 193): `𝒰(𝒜(R; S)) = 𝒰(R)`. -/
theorem isUnit_stepHom_iff (hS : ∀ s : S, ¬ IsUnit (s : R)) (r : R) :
    IsUnit (stepHom R S r) ↔ IsUnit r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (stepHom R S)⟩
  obtain ⟨u, hu⟩ := h
  have h1 : (stepHom R S r) * ((u⁻¹ : (Step R S)ˣ) : Step R S) = 1 := by
    rw [← hu]; exact u.mul_inv
  have hab := congrArg (fun z : Step R S ↦ (z : StepFrac R S)) h1
  push_cast at hab
  rcases exists_baseHom_of_mul_eq_baseHom (stepHom R S r).property ((u⁻¹ : (Step R S)ˣ) : Step R S).property
    (c := 1) one_ne_zero (by rw [hab, map_one]) with ⟨c₁, c₂, hp, h2, -⟩ | ⟨s, hsd⟩
  · have hrc : r = c₁ := baseHom_injective R S h2
    exact hrc ▸ IsUnit.of_mul_eq_one _ hp
  · exact absurd (isUnit_of_dvd_unit hsd isUnit_one) (hS s)

omit [IsDomain R] in
theorem le_of_isUnit_nfCoef' (hS : ∀ s : S, ¬ IsUnit (s : R)) {F : Finset S} {d e : S →₀ ℕ}
    (hd : d.support ⊆ F) (h : IsUnit (nfCoef R S F d e)) : d ≤ e :=
  le_of_forall_mem hd fun _ hs ↦ le_of_isUnit_nfCoef hS h hs

theorem exists_stepHom_of_isUnit (hS : ∀ s : S, ¬ IsUnit (s : R)) {x : Step R S} (h : IsUnit x) :
    ∃ r : R, IsUnit r ∧ x = stepHom R S r := by
  obtain ⟨u, hu⟩ := h
  have h1 : x * ((u⁻¹ : (Step R S)ˣ) : Step R S) = 1 := by rw [← hu]; exact u.mul_inv
  have hab := congrArg (fun z : Step R S ↦ (z : StepFrac R S)) h1
  push_cast at hab
  rcases exists_baseHom_of_mul_eq_baseHom x.property ((u⁻¹ : (Step R S)ˣ) : Step R S).property
    (c := 1) one_ne_zero (by rw [hab, map_one]) with ⟨c₁, c₂, hp, h2, -⟩ | ⟨s, hsd⟩
  · exact ⟨c₁, IsUnit.of_mul_eq_one _ hp, Subtype.ext h2⟩
  · exact absurd (isUnit_of_dvd_unit hsd isUnit_one) (hS s)

/-- **Roitman, Lemma 3.2(4)** (p. 193): if `S ⊆ ℛed(R)`, then atoms of `R` stay atoms in
`𝒜(R; S)`. -/
theorem irreducible_stepHom (hS : ∀ s : S, (s : R) ∈ Red R) {r : R} (hr : Irreducible r) :
    Irreducible (stepHom R S r) := by
  have hSu : ∀ s : S, ¬ IsUnit (s : R) := fun s ↦ not_isUnit_of_mem_red (hS s)
  refine ⟨fun h ↦ hr.not_isUnit ((isUnit_stepHom_iff hSu r).mp h), fun a b hab ↦ ?_⟩
  have hval : (a : StepFrac R S) * (b : StepFrac R S) = baseHom R S r := by
    have := congrArg (fun z : Step R S ↦ (z : StepFrac R S)) hab.symm
    push_cast at this
    exact this
  rcases exists_baseHom_of_mul_eq_baseHom a.property b.property hr.ne_zero hval with
    ⟨c₁, c₂, hp, h1, h2⟩ | ⟨s, hsd⟩
  · rcases hr.isUnit_or_isUnit hp.symm with h | h
    · exact Or.inl ((Subtype.ext h1 : a = stepHom R S c₁) ▸ (isUnit_stepHom_iff hSu c₁).mpr h)
    · exact Or.inr ((Subtype.ext h2 : b = stepHom R S c₂) ▸ (isUnit_stepHom_iff hSu c₂).mpr h)
  · exfalso
    obtain ⟨-, p, q, hp, hq, hspq⟩ := hS s
    obtain ⟨t, ht⟩ := hsd
    rcases hr.isUnit_or_isUnit (show r = p * (q * t) by rw [ht, hspq]; ring) with h | h
    · exact hp h
    · exact hq (isUnit_of_mul_isUnit_left h)

/-- **Roitman, Lemma 3.2(5)**, first factor (p. 193): `X_s` is an atom of `𝒜(R; S)`. -/
theorem irreducible_xElt (hS : ∀ s : S, (s : R) ∈ Red R) (s : S) :
    Irreducible (xElt R S s) := by
  classical
  have hSu : ∀ s : S, ¬ IsUnit (s : R) := fun s ↦ not_isUnit_of_mem_red (hS s)
  constructor
  · intro h
    obtain ⟨r, -, hr⟩ := exists_stepHom_of_isUnit hSu h
    have : (MvPolynomial.X s : StepPoly R S) = C r :=
      IsFractionRing.injective (StepPoly R S) (StepFrac R S) (congrArg Subtype.val hr)
    have h0 : (0 : R) = r := by simpa using congrArg (fun p : StepPoly R S ↦ p.coeff 0) this
    have h1 : (1 : R) = 0 := by
      simpa [← h0] using congrArg (fun p : StepPoly R S ↦ p.coeff (Finsupp.single s 1)) this
    exact one_ne_zero h1
  · intro a b hab
    have hstart : (a : StepFrac R S) * (b : StepFrac R S) * monGen R S 0 =
        algebraMap (StepPoly R S) (StepFrac R S) (monomial (Finsupp.single s 1) 1) := by
      rw [monGen_zero, mul_one]
      have := congrArg (fun z : Step R S ↦ (z : StepFrac R S)) hab.symm
      push_cast at this
      rw [this]
      rw [← X_pow_eq_monomial, pow_one]
      rfl
    obtain ⟨d₁, e₁, d₂, e₂, F, c₁, c₂, hsF, hd₁, hd₂, ha', hb', hsum, hprod, hn₁, hn₂⟩ :=
      exists_monomial_of_mul {s} a.property b.property one_ne_zero hstart
    have hsF' : s ∈ F := hsF (Finset.mem_singleton_self s)
    have hu₁ : IsUnit c₁ := IsUnit.of_mul_eq_one _ hprod
    have hu₂ : IsUnit c₂ := IsUnit.of_mul_eq_one_right _ hprod
    have hle₁ : d₁ ≤ e₁ := le_of_isUnit_nfCoef' hSu hd₁ (isUnit_of_dvd_unit hn₁ hu₁)
    have hle₂ : d₂ ≤ e₂ := le_of_isUnit_nfCoef' hSu hd₂ (isUnit_of_dvd_unit hn₂ hu₂)
    rw [add_zero] at hsum
    have hpt : ∀ t : S, (e₁ t - d₁ t) + (e₂ t - d₂ t) = (Finsupp.single s 1 : S →₀ ℕ) t := by
      intro t
      have h1 := Finsupp.le_def.mp hle₁ t
      have h2 := Finsupp.le_def.mp hle₂ t
      have := congrArg (fun z ↦ z t) hsum
      simp only [Finsupp.add_apply] at this
      omega
    by_cases hcase : e₁ s = d₁ s
    · refine Or.inl ?_
      have : e₁ = d₁ := by
        refine Finsupp.ext fun t ↦ ?_
        rcases eq_or_ne t s with rfl | hts
        · exact hcase
        · have := hpt t
          rw [Finsupp.single_eq_of_ne' (Ne.symm hts : s ≠ t)] at this
          have h1 := Finsupp.le_def.mp hle₁ t
          omega
      rw [this] at ha'
      exact (Subtype.ext (eq_baseHom_of_mul_monGen ha') : a = stepHom R S c₁) ▸
        (isUnit_stepHom_iff hSu c₁).mpr hu₁
    · refine Or.inr ?_
      have : e₂ = d₂ := by
        refine Finsupp.ext fun t ↦ ?_
        have h1 := Finsupp.le_def.mp hle₁ t
        have h2 := Finsupp.le_def.mp hle₂ t
        have ht := hpt t
        rcases eq_or_ne t s with rfl | hts
        · simp only [Finsupp.single_eq_same] at ht
          omega
        · rw [Finsupp.single_eq_of_ne' (Ne.symm hts : s ≠ t)] at ht
          omega
      rw [this] at hb'
      exact (Subtype.ext (eq_baseHom_of_mul_monGen hb') : b = stepHom R S c₂) ▸
        (isUnit_stepHom_iff hSu c₂).mpr hu₂

/-- A sharpening used for the second factor of Roitman's Lemma 3.2(5): if a product of powers of
nonunits divides the nonzero nonunit `s`, and `s` itself occurs in it, then `s` occurs to the
first power and nothing else occurs at all. -/
theorem exponents_of_prod_dvd (hSu : ∀ s : S, ¬ IsUnit (s : R)) {F : Finset S} {ex : S → ℕ}
    {s : S} (hsF : s ∈ F) (hs0 : (s : R) ≠ 0) (hex : 1 ≤ ex s)
    (hdvd : (∏ t ∈ F, (t : R) ^ ex t) ∣ (s : R)) :
    ex s = 1 ∧ ∀ t ∈ F, t ≠ s → ex t = 0 := by
  classical
  set Q : R := (s : R) ^ (ex s - 1) * ∏ t ∈ F.erase s, (t : R) ^ ex t with hQ
  have hsplit : (∏ t ∈ F, (t : R) ^ ex t) = (s : R) * Q := by
    rw [hQ, ← mul_assoc, ← pow_succ']
    rw [show ex s - 1 + 1 = ex s by omega]
    exact (Finset.mul_prod_erase F _ hsF).symm
  obtain ⟨w, hw⟩ := hdvd
  rw [hsplit, mul_assoc] at hw
  have hQw : Q * w = 1 := by
    have h : (s : R) * 1 = (s : R) * (Q * w) := by rw [mul_one]; exact hw
    exact (mul_left_cancel₀ hs0 h).symm
  have hQu : IsUnit Q := IsUnit.of_mul_eq_one _ hQw
  have h1 : IsUnit ((s : R) ^ (ex s - 1)) :=
    isUnit_of_dvd_unit (Dvd.intro _ rfl) hQu
  have h2 : ∀ t ∈ F.erase s, IsUnit ((t : R) ^ ex t) := by
    intro t ht
    refine isUnit_of_dvd_unit ((Finset.dvd_prod_of_mem (fun i : S ↦ (i : R) ^ ex i) ht).trans ?_) hQu
    exact Dvd.intro_left _ rfl
  constructor
  · by_contra hne
    have : 1 ≤ ex s - 1 := by omega
    exact hSu s (isUnit_of_dvd_unit (dvd_pow_self (s : R) (by omega)) h1)
  · intro t htF hts
    by_contra hne
    exact hSu t (isUnit_of_dvd_unit (dvd_pow_self (t : R) hne)
      (h2 t (Finset.mem_erase.mpr ⟨hts, htF⟩)))

/-- **Roitman, Lemma 3.2(5)**, second factor (p. 193): `s / X_s` is an atom of `𝒜(R; S)`. -/
theorem irreducible_divElt (hS : ∀ s : S, (s : R) ∈ Red R) (s : S) :
    Irreducible (divElt R S s) := by
  classical
  have hSu : ∀ s : S, ¬ IsUnit (s : R) := fun s ↦ not_isUnit_of_mem_red (hS s)
  have hs0 : (s : R) ≠ 0 := ne_zero_of_mem_red (hS s)
  constructor
  · intro h
    obtain ⟨r, -, hr⟩ := exists_stepHom_of_isUnit hSu h
    have hfield : baseHom R S (s : R) = baseHom R S r * xGen R S s := by
      have hdg : divGen R S s = baseHom R S (s : R) / xGen R S s := rfl
      have h0 : divGen R S s = baseHom R S r := congrArg Subtype.val hr
      rw [hdg, div_eq_iff (xGen_ne_zero R S s)] at h0
      exact h0
    have hpoly : (C (s : R) : StepPoly R S) = C r * MvPolynomial.X s :=
      IsFractionRing.injective (StepPoly R S) (StepFrac R S) (by
        rw [map_mul]; exact hfield)
    rw [C_mul_X_eq_monomial] at hpoly
    have : (s : R) = 0 := by
      have := congrArg (fun p : StepPoly R S ↦ p.coeff 0) hpoly
      simpa [Finsupp.single_eq_zero] using this
    exact hs0 this
  · intro a b hab
    have hstart : (a : StepFrac R S) * (b : StepFrac R S) * monGen R S (Finsupp.single s 1) =
        algebraMap (StepPoly R S) (StepFrac R S) (monomial 0 (s : R)) := by
      have hv := congrArg (fun z : Step R S ↦ (z : StepFrac R S)) hab.symm
      push_cast at hv
      have hdg : ((divElt R S s : Step R S) : StepFrac R S)
          = baseHom R S (s : R) / xGen R S s := rfl
      rw [hv, monGen_single_one, hdg, div_mul_cancel₀ _ (xGen_ne_zero R S s),
        monomial_zero']
      rfl
    obtain ⟨d₁, e₁, d₂, e₂, F, c₁, c₂, hsF, hd₁, hd₂, ha', hb', hsum, hprod, hn₁, hn₂⟩ :=
      exists_monomial_of_mul {s} a.property b.property hs0 hstart
    have hsF' : s ∈ F := hsF (Finset.mem_singleton_self s)
    rw [zero_add] at hsum
    set ex : S → ℕ := fun t ↦ (d₁ t - e₁ t) + (d₂ t - e₂ t) with hexdef
    have hsumpt : ∀ t : S, d₁ t + d₂ t = e₁ t + e₂ t + (Finsupp.single s 1 : S →₀ ℕ) t := by
      intro t
      have := congrArg (fun z ↦ z t) hsum
      simp only [Finsupp.add_apply] at this
      omega
    have hexs : 1 ≤ ex s := by
      have := hsumpt s
      simp only [Finsupp.single_eq_same] at this
      simp only [hexdef]
      omega
    have hP : (∏ t ∈ F, (t : R) ^ ex t) = nfCoef R S F d₁ e₁ * nfCoef R S F d₂ e₂ := by
      rw [nfCoef, nfCoef, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ ↦ pow_add _ _ _
    have hPdvd : (∏ t ∈ F, (t : R) ^ ex t) ∣ (s : R) := by
      rw [hP, ← hprod]
      exact mul_dvd_mul hn₁ hn₂
    obtain ⟨hex1, hex0⟩ := exponents_of_prod_dvd hSu hsF' hs0 hexs hPdvd
    have hout : ∀ t : S, t ∉ F → d₁ t = 0 ∧ d₂ t = 0 := by
      intro t ht
      constructor
      · by_contra h0; exact ht (hd₁ (Finsupp.mem_support_iff.mpr h0))
      · by_contra h0; exact ht (hd₂ (Finsupp.mem_support_iff.mpr h0))
    by_cases hcase : d₁ s = e₁ s
    · refine Or.inl ?_
      have hde : d₁ = e₁ := by
        refine Finsupp.ext fun t ↦ ?_
        rcases eq_or_ne t s with rfl | hts
        · exact hcase
        · have hst : (Finsupp.single s 1 : S →₀ ℕ) t = 0 := by
            simp [Ne.symm hts]
          have hpt := hsumpt t
          by_cases htF : t ∈ F
          · have := hex0 t htF hts
            simp only [hexdef] at this
            omega
          · obtain ⟨h1, h2⟩ := hout t htF
            omega
      rw [hde] at ha'
      have hnf₁ : nfCoef R S F d₁ e₁ = 1 := by
        rw [nfCoef, hde]
        simp
      have hnf₂ : nfCoef R S F d₂ e₂ = (s : R) := by
        rw [nfCoef, ← Finset.mul_prod_erase F _ hsF']
        have hds : d₂ s - e₂ s = 1 := by
          have := hsumpt s
          simp only [Finsupp.single_eq_same] at this
          have hx := hex1
          simp only [hexdef] at hx
          omega
        rw [hds, pow_one, Finset.prod_eq_one, mul_one]
        intro t ht
        obtain ⟨hts, htF⟩ := Finset.mem_erase.mp ht
        have := hex0 t htF hts
        simp only [hexdef] at this
        rw [show d₂ t - e₂ t = 0 by omega, pow_zero]
      rw [hnf₂] at hn₂
      obtain ⟨m, hm⟩ := hn₂
      have key : (s : R) * 1 = (s : R) * (c₁ * m) := by
        rw [mul_one]
        conv_lhs => rw [← hprod, hm]
        ring
      have hu₁ : IsUnit c₁ := IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hs0 key).symm
      exact (Subtype.ext (eq_baseHom_of_mul_monGen ha') : a = stepHom R S c₁) ▸
        (isUnit_stepHom_iff hSu c₁).mpr hu₁
    · refine Or.inr ?_
      have hds1 : d₁ s - e₁ s = 1 := by
        have := hsumpt s
        simp only [Finsupp.single_eq_same] at this
        have hx := hex1
        simp only [hexdef] at hx
        omega
      have hde : d₂ = e₂ := by
        refine Finsupp.ext fun t ↦ ?_
        rcases eq_or_ne t s with rfl | hts
        · have := hsumpt t
          simp only [Finsupp.single_eq_same] at this
          have hx := hex1
          simp only [hexdef] at hx
          omega
        · have hst : (Finsupp.single s 1 : S →₀ ℕ) t = 0 := by
            simp [Ne.symm hts]
          have hpt := hsumpt t
          by_cases htF : t ∈ F
          · have := hex0 t htF hts
            simp only [hexdef] at this
            omega
          · obtain ⟨h1, h2⟩ := hout t htF
            omega
      rw [hde] at hb'
      have hnf₁ : nfCoef R S F d₁ e₁ = (s : R) := by
        rw [nfCoef, ← Finset.mul_prod_erase F _ hsF', hds1, pow_one, Finset.prod_eq_one, mul_one]
        intro t ht
        obtain ⟨hts, htF⟩ := Finset.mem_erase.mp ht
        have := hex0 t htF hts
        simp only [hexdef] at this
        rw [show d₁ t - e₁ t = 0 by omega, pow_zero]
      rw [hnf₁] at hn₁
      obtain ⟨m, hm⟩ := hn₁
      have key : (s : R) * 1 = (s : R) * (m * c₂) := by
        rw [mul_one]
        conv_lhs => rw [← hprod, hm]
        ring
      have hu₂ : IsUnit c₂ := IsUnit.of_mul_eq_one_right _ (mul_left_cancel₀ hs0 key).symm
      exact (Subtype.ext (eq_baseHom_of_mul_monGen hb') : b = stepHom R S c₂) ▸
        (isUnit_stepHom_iff hSu c₂).mpr hu₂

end Lemma32

/-! ## Roitman's Theorem 3.3: units and atoms of `𝒜^∞(R)` -/

section Theorem33

variable (R : Type u) [CommRing R] [IsDomain R]

theorem stageHom_eq (n : ℕ) :
    stageHom R n = stepHom (Stage R n) (Red (Stage R n)) := rfl

theorem red_self (n : ℕ) (s : (Red (Stage R n) : Set (Stage R n))) :
    (s : Stage R n) ∈ Red (Stage R n) := s.property

/-- **Roitman, Theorem 3.3(2)**, one step: `𝒰(𝒜(D)) = 𝒰(D)`. -/
theorem isUnit_stageHom_iff (n : ℕ) (x : Stage R n) :
    IsUnit (stageHom R n x) ↔ IsUnit x :=
  isUnit_stepHom_iff (fun s ↦ not_isUnit_of_mem_red s.property) x

/-- **Roitman, Theorem 3.3(4)**, one step: atoms of `𝒜ⁿ(R)` stay atoms in `𝒜ⁿ⁺¹(R)`. -/
theorem irreducible_stageHom {n : ℕ} {x : Stage R n} (hx : Irreducible x) :
    Irreducible (stageHom R n x) :=
  irreducible_stepHom (fun s ↦ s.property) hx

theorem isUnit_stageMap_iff {n m : ℕ} (h : n ≤ m) (x : Stage R n) :
    IsUnit (stageMap R n m h x) ↔ IsUnit x := by
  induction m, h using Nat.le_induction with
  | base => simp [stageMap_self]
  | succ m hm ih =>
    rw [stageMap_succ R n m hm (by omega), RingHom.comp_apply, isUnit_stageHom_iff, ih]

theorem irreducible_stageMap {n m : ℕ} (h : n ≤ m) {x : Stage R n} (hx : Irreducible x) :
    Irreducible (stageMap R n m h x) := by
  induction m, h using Nat.le_induction with
  | base => simpa [stageMap_self] using hx
  | succ m hm ih =>
    rw [stageMap_succ R n m hm (by omega), RingHom.comp_apply]
    exact irreducible_stageHom R ih

/-- **Roitman, Theorem 3.3(2)** (p. 194): `𝒰(𝒜^∞(R)) = 𝒰(R)`, in the form needed below. -/
theorem isUnit_ofStage_iff (n : ℕ) (x : Stage R n) :
    IsUnit (ofStage R n x) ↔ IsUnit x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (ofStage R n)⟩
  obtain ⟨u, hu⟩ := h
  obtain ⟨m, y, hy⟩ := exists_of R ((u⁻¹ : (AtomicClosure R)ˣ) : AtomicClosure R)
  have hmul : ofStage R n x * ofStage R m y = 1 := by rw [hy, ← hu]; exact u.mul_inv
  set k := max n m with hk
  have hnk : n ≤ k := le_max_left n m
  have hmk : m ≤ k := le_max_right n m
  have hk1 : ofStage R k (stageMap R n k hnk x * stageMap R m k hmk y) = ofStage R k 1 := by
    rw [map_mul, ofStage_stageMap, ofStage_stageMap, hmul, map_one]
  have hk2 : stageMap R n k hnk x * stageMap R m k hmk y = 1 := ofStage_injective R k hk1
  exact (isUnit_stageMap_iff R hnk x).mp (IsUnit.of_mul_eq_one _ hk2)

/-- **Roitman, Theorem 3.3(4)** (p. 194): atoms of any stage stay atoms in `𝒜^∞(R)`. -/
theorem irreducible_ofStage {n : ℕ} {x : Stage R n} (hx : Irreducible x) :
    Irreducible (ofStage R n x) := by
  refine ⟨fun h ↦ hx.not_isUnit ((isUnit_ofStage_iff R n x).mp h), fun a b hab ↦ ?_⟩
  obtain ⟨i, a', ha'⟩ := exists_of R a
  obtain ⟨j, b', hb'⟩ := exists_of R b
  set k := max n (max i j) with hk
  have hnk : n ≤ k := le_max_left _ _
  have hik : i ≤ k := (le_max_left i j).trans (le_max_right _ _)
  have hjk : j ≤ k := (le_max_right i j).trans (le_max_right _ _)
  have hkey : stageMap R n k hnk x = stageMap R i k hik a' * stageMap R j k hjk b' := by
    refine ofStage_injective R k ?_
    rw [map_mul, ofStage_stageMap, ofStage_stageMap, ofStage_stageMap, ha', hb', hab]
  rcases (irreducible_stageMap R hnk hx).isUnit_or_isUnit hkey with h | h
  · have hu := ((isUnit_stageMap_iff R hik a').mp h).map (ofStage R i)
    rw [ha'] at hu
    exact Or.inl hu
  · have hu := ((isUnit_stageMap_iff R hjk b').mp h).map (ofStage R j)
    rw [hb'] at hu
    exact Or.inr hu

/-- **Roitman, Theorem 3.3(5)** (p. 194): *any reducible element of `𝒜^∞(R)` is a product of two
atoms of `𝒜^∞(R)`*. -/
theorem exists_irreducible_mul_of_mem_red {t : AtomicClosure R} (ht : t ∈ Red (AtomicClosure R)) :
    ∃ p q : AtomicClosure R, Irreducible p ∧ Irreducible q ∧ t = p * q := by
  obtain ⟨ht0, a, b, hau, hbu, htab⟩ := ht
  obtain ⟨i, a', ha'⟩ := exists_of R a
  obtain ⟨j, b', hb'⟩ := exists_of R b
  set k := max i j with hk
  have hik : i ≤ k := le_max_left i j
  have hjk : j ≤ k := le_max_right i j
  set A' := stageMap R i k hik a' with hA'
  set B' := stageMap R j k hjk b' with hB'
  have hAB : ofStage R k (A' * B') = t := by
    rw [map_mul, hA', hB', ofStage_stageMap, ofStage_stageMap, ha', hb', htab]
  have hA'u : ¬ IsUnit A' := by
    intro h
    have hu := ((isUnit_stageMap_iff R hik a').mp h).map (ofStage R i)
    rw [ha'] at hu
    exact hau hu
  have hB'u : ¬ IsUnit B' := by
    intro h
    have hu := ((isUnit_stageMap_iff R hjk b').mp h).map (ofStage R j)
    rw [hb'] at hu
    exact hbu hu
  have hne : A' * B' ≠ 0 := by
    intro h0
    exact ht0 (by rw [← hAB, h0, map_zero])
  have hred : A' * B' ∈ Red (Stage R k) := ⟨hne, A', B', hA'u, hB'u, rfl⟩
  obtain ⟨P, Q, hP, hQ, hPQ⟩ : ∃ P Q : Stage R (k + 1), Irreducible P ∧ Irreducible Q ∧
      stageHom R k (A' * B') = P * Q :=
    ⟨_, _, irreducible_xElt (fun s ↦ s.property) _, irreducible_divElt (fun s ↦ s.property) _,
      stageHom_eq_xElt_mul_divElt R k ⟨A' * B', hred⟩⟩
  have hstep : stageMap R k (k + 1) (by omega) = stageHom R k := by
    rw [stageMap_succ R k k le_rfl (by omega), stageMap_self]
    exact RingHom.comp_id _
  refine ⟨ofStage R (k + 1) P, ofStage R (k + 1) Q, irreducible_ofStage R hP,
    irreducible_ofStage R hQ, ?_⟩
  calc t = ofStage R k (A' * B') := hAB.symm
    _ = ofStage R (k + 1) (stageHom R k (A' * B')) := by rw [← hstep, ofStage_stageMap]
    _ = ofStage R (k + 1) (P * Q) := by rw [hPQ]
    _ = ofStage R (k + 1) P * ofStage R (k + 1) Q := map_mul _ _ _

/-- **`𝒜^∞(R)` is an atomic domain**: every nonzero nonunit is a finite product of atoms.  By
Theorem 3.3(5) the product can always be taken to have length one or two. -/
theorem atomicClosure_atomic (t : AtomicClosure R) (ht0 : t ≠ 0) (htu : ¬ IsUnit t) :
    ∃ f : List (AtomicClosure R), (∀ b ∈ f, Irreducible b) ∧ f.prod = t := by
  by_cases hirr : Irreducible t
  · exact ⟨[t], by simpa using hirr, by simp⟩
  · have hred : t ∈ Red (AtomicClosure R) :=
      not_not.mp fun h ↦ hirr ((irreducible_iff_notMem_red ht0 htu).mpr h)
    obtain ⟨p, q, hp, hq, hpq⟩ := exists_irreducible_mul_of_mem_red R hred
    exact ⟨[p, q], by simpa using ⟨hp, hq⟩, by simpa using hpq.symm⟩

theorem isUnit_toAtomicClosure_iff (r : R) : IsUnit (toAtomicClosure R r) ↔ IsUnit r :=
  isUnit_ofStage_iff R 0 r

/-- A domain in which every reducible element is a product of exactly two atoms, and which has at
least one nonzero nonunit, is **not** a GCD domain: if `a` is a nonzero nonunit then `a³` is
reducible, hence a product `p * q` of two atoms; in a GCD domain atoms are prime, so `p ∣ a`, and
cancelling `p` exhibits the atom `q` as a product of two nonunits. -/
theorem not_isGCDMonoid_of_red_eq_mul_irreducible {A : Type*} [CommRing A] [IsDomain A] {a : A}
    (ha0 : a ≠ 0) (hau : ¬ IsUnit a)
    (hred : ∀ t : A, t ∈ Red A → ∃ p q : A, Irreducible p ∧ Irreducible q ∧ t = p * q) :
    ¬ IsGCDMonoid A := by
  intro _
  have ha2 : ¬ IsUnit (a ^ 2) := by
    intro h
    rw [sq] at h
    exact hau (isUnit_of_mul_isUnit_left h)
  have h3 : a ^ 3 ∈ Red A := ⟨pow_ne_zero 3 ha0, a, a ^ 2, hau, ha2, by ring⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := hred _ h3
  have hpp : Prime p := hp.prime
  obtain ⟨b, rfl⟩ : p ∣ a := hpp.dvd_of_dvd_pow (n := 3) ⟨q, hpq⟩
  have hq' : q = p * (p * b ^ 3) := by
    have hcancel : p * (p * (p * b ^ 3)) = p * q := by rw [← hpq]; ring
    exact (mul_left_cancel₀ hpp.ne_zero hcancel).symm
  rcases hq.isUnit_or_isUnit hq' with h | h
  · exact hp.not_isUnit h
  · exact hp.not_isUnit (isUnit_of_mul_isUnit_left h)

/-- **Roitman, Example 5.1** (p. 196), the "not weak GCD" half in the weaker `GCD` form: as soon
as `R` has a nonzero nonunit, `𝒜^∞(R)` fails to be a GCD domain. -/
theorem not_isGCDMonoid_atomicClosure {a : R} (ha0 : a ≠ 0) (hau : ¬ IsUnit a) :
    ¬ IsGCDMonoid (AtomicClosure R) := by
  refine not_isGCDMonoid_of_red_eq_mul_irreducible (a := toAtomicClosure R a) ?_ ?_
    (fun t ht ↦ exists_irreducible_mul_of_mem_red R ht)
  · simpa using fun h ↦ ha0 (toAtomicClosure_injective R (by simpa using h))
  · rw [isUnit_toAtomicClosure_iff]
    exact hau

end Theorem33

/-! ## Roitman's Lemma 3.2(6): maximal common divisors descend from `𝒜(R; S)` to `R` -/

section StepMCD

variable (R : Type u) [CommRing R] [IsDomain R] (S : Set R)

/-- `∏_t t^{q t - p t}`: the element of `R` that the "Laurent monomial" `c · X^{q-p}` of
`𝒜(R; S)` contributes to a common divisor living in `R`. -/
noncomputable def shiftCoef (p q : S →₀ ℕ) : R := ∏ t ∈ q.support, (t : R) ^ (q t - p t)

/-- `∏_t (t / X_t)^{β t}`. -/
noncomputable def divMon (β : S →₀ ℕ) : StepFrac R S :=
  ∏ t ∈ β.support, divGen R S t ^ β t

variable {R S}

omit [IsDomain R] in
theorem monGen_eq_prod (α : S →₀ ℕ) :
    monGen R S α = ∏ t ∈ α.support, xGen R S t ^ α t := by
  rw [monGen, ← prod_X_pow_eq_monomial, map_prod]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [map_pow]; rfl

theorem monGen_mem (α : S →₀ ℕ) : monGen R S α ∈ stepSubring R S := by
  rw [monGen_eq_prod]
  exact Subring.prod_mem _ fun t _ ↦ Subring.pow_mem _ (xGen_mem R S t) _

theorem divMon_mem (β : S →₀ ℕ) : divMon R S β ∈ stepSubring R S :=
  Subring.prod_mem _ fun t _ ↦ Subring.pow_mem _ (divGen_mem R S t) _

theorem divMon_mul_monGen (β : S →₀ ℕ) :
    divMon R S β * monGen R S β = baseHom R S (∏ t ∈ β.support, (t : R) ^ β t) := by
  rw [divMon, monGen_eq_prod, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← mul_pow, mul_comm, xGen_mul_divGen, map_pow]

omit [IsDomain R] in
theorem shiftCoef_eq_prod (p q : S →₀ ℕ) :
    shiftCoef R S p q = ∏ t ∈ (q - p).support, (t : R) ^ (q - p) t := by
  classical
  have hsub : (q - p).support ⊆ q.support := by
    intro t ht
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at ht
    rw [Finsupp.mem_support_iff]
    omega
  have hprod := Finset.prod_subset (f := fun t : S ↦ (t : R) ^ (q t - p t)) hsub (by
    intro t _ ht
    rw [Finsupp.mem_support_iff] at ht
    push Not at ht
    rw [Finsupp.tsub_apply] at ht
    rw [show q t - p t = 0 by omega, pow_zero])
  rw [shiftCoef, ← hprod]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [Finsupp.tsub_apply]

omit [IsDomain R] in
theorem nfCoef_eq_shiftCoef {p q d₂ e₂ : S →₀ ℕ} {F : Finset S} (hq : q.support ⊆ F)
    (h : ∀ t : S, q t + e₂ t = p t + d₂ t) : nfCoef R S F d₂ e₂ = shiftCoef R S p q := by
  have h1 : nfCoef R S F d₂ e₂ = ∏ t ∈ F, (t : R) ^ (q t - p t) := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have := h t
    congr 1
    omega
  rw [h1, shiftCoef]
  refine (Finset.prod_subset hq ?_).symm
  intro t _ ht
  rw [Finsupp.mem_support_iff] at ht
  push Not at ht
  rw [ht]
  simp

/-- The shape of a divisor of a nonzero element of `R` inside `𝒜(R; S)`: it is a "Laurent
monomial" `c₁ · X^{q-p}`. -/
theorem exists_shape_of_dvd_baseHom {d z : StepFrac R S} (hd : d ∈ stepSubring R S)
    (hz : z ∈ stepSubring R S) {c : R} (hc : c ≠ 0) (hdz : d * z = baseHom R S c) :
    ∃ (p q : S →₀ ℕ) (c₁ : R), c₁ ≠ 0 ∧
      d * monGen R S p = algebraMap (StepPoly R S) (StepFrac R S) (monomial q c₁) := by
  have hstart : d * z * monGen R S 0
      = algebraMap (StepPoly R S) (StepFrac R S) (monomial 0 c) := by
    rw [monGen_zero, mul_one, hdz, monomial_zero']
    rfl
  obtain ⟨d₁, e₁, d₂, e₂, F, c₁, c₂, -, -, -, ha', -, -, hprod, -, -⟩ :=
    exists_monomial_of_mul ∅ hd hz hc hstart
  exact ⟨d₁, e₁, c₁, fun h0 ↦ hc (by rw [← hprod, h0, zero_mul]), ha'⟩

/-- Whatever a Laurent monomial `d = c₁ X^{q-p}` of `𝒜(R; S)` divides in `R`, the honest element
`c₁ · ∏_t t^{q t - p t}` of `R` divides too. -/
theorem shiftCoef_mul_dvd {d : StepFrac R S} {p q : S →₀ ℕ} {c₁ : R} (hc₁ : c₁ ≠ 0)
    (hd : d * monGen R S p = algebraMap (StepPoly R S) (StepFrac R S) (monomial q c₁))
    {v : R} (hv : v ≠ 0) {z : StepFrac R S} (hz : z ∈ stepSubring R S)
    (hdz : d * z = baseHom R S v) :
    c₁ * shiftCoef R S p q ∣ v := by
  classical
  obtain ⟨d₂, g₂, h₂, k₂⟩ := isStepNF_of_mem hz
  have hinj := IsFractionRing.injective (StepPoly R S) (StepFrac R S)
  have key : monomial q c₁ * g₂ = monomial (p + d₂) v := by
    refine hinj ?_
    rw [map_mul, ← hd, ← h₂]
    calc (d * monGen R S p) * (z * monGen R S d₂)
        = (d * z) * (monGen R S p * monGen R S d₂) := by ring
      _ = baseHom R S v * monGen R S (p + d₂) := by rw [hdz, monGen_add]
      _ = algebraMap (StepPoly R S) (StepFrac R S) (monomial (p + d₂) v) := by
          rw [monGen, show baseHom R S v
            = algebraMap (StepPoly R S) (StepFrac R S) (C v) from rfl, ← map_mul,
            C_mul_monomial, mul_one]
  obtain ⟨e₁, e₂, a₁, a₂, hsum, hprod, hm₁, hm₂⟩ := eq_monomial_of_mul_eq_monomial hv key
  have hq : q = e₁ ∧ c₁ = a₁ := by
    rcases monomial_eq_monomial_iff .. |>.mp hm₁ with h | ⟨h, -⟩
    · exact h
    · exact absurd h hc₁
  obtain ⟨rfl, rfl⟩ := hq
  set F : Finset S := d₂.support ∪ q.support with hF
  have hd₂F : d₂.support ⊆ F := Finset.subset_union_left
  have hqF : q.support ⊆ F := Finset.subset_union_right
  have hnf := k₂ F hd₂F e₂
  have hcoeff : (monomial e₂ a₂ : StepPoly R S).coeff e₂ = a₂ := by simp
  rw [hm₂, hcoeff] at hnf
  rw [nfCoef_eq_shiftCoef (p := p) (q := q) hqF (fun t ↦ by
    have := congrArg (fun z ↦ z t) hsum
    simpa only [Finsupp.add_apply] using this)] at hnf
  rw [← hprod]
  exact mul_dvd_mul_left c₁ hnf

/-- ... and `d` divides that element of `R` inside `𝒜(R; S)`, so it is a *bigger* common divisor
than `d`.  This is what makes Roitman's Lemma 2.5/3.2(6) work. -/
theorem dvd_baseHom_shiftCoef {d : StepFrac R S} {p q : S →₀ ℕ} {c₁ : R}
    (hd : d * monGen R S p = algebraMap (StepPoly R S) (StepFrac R S) (monomial q c₁)) :
    ∃ z ∈ stepSubring R S, d * z = baseHom R S (c₁ * shiftCoef R S p q) := by
  classical
  set β : S →₀ ℕ := q - p with hβ
  set α : S →₀ ℕ := p - q with hα
  have hαβ : α + q = β + p := by
    refine Finsupp.ext fun t ↦ ?_
    simp only [hα, hβ, Finsupp.add_apply, Finsupp.tsub_apply]
    omega
  refine ⟨divMon R S β * monGen R S α,
    Subring.mul_mem _ (divMon_mem β) (monGen_mem α), ?_⟩
  have hcancel : (d * (divMon R S β * monGen R S α)) * monGen R S (p + β)
      = baseHom R S (c₁ * shiftCoef R S p q) * monGen R S (p + β) := by
    calc (d * (divMon R S β * monGen R S α)) * monGen R S (p + β)
        = (d * monGen R S p) * ((divMon R S β * monGen R S β) * monGen R S α) := by
          rw [monGen_add]; ring
      _ = algebraMap (StepPoly R S) (StepFrac R S) (monomial q c₁)
            * (baseHom R S (shiftCoef R S p q) * monGen R S α) := by
          rw [hd, divMon_mul_monGen, ← shiftCoef_eq_prod]
      _ = algebraMap (StepPoly R S) (StepFrac R S)
            (monomial q c₁ * C (shiftCoef R S p q) * monomial α 1) := by
          rw [map_mul, map_mul, monGen, ← mul_assoc]
          rfl
      _ = algebraMap (StepPoly R S) (StepFrac R S) (monomial (q + α) (c₁ * shiftCoef R S p q)) := by
          congr 1
          rw [mul_comm (monomial q c₁), C_mul_monomial, monomial_mul_monomial, mul_one,
            add_comm q α, mul_comm (shiftCoef R S p q) c₁]
      _ = baseHom R S (c₁ * shiftCoef R S p q) * monGen R S (p + β) := by
          rw [monGen, show baseHom R S (c₁ * shiftCoef R S p q)
            = algebraMap (StepPoly R S) (StepFrac R S) (C (c₁ * shiftCoef R S p q)) from rfl,
            ← map_mul, C_mul_monomial, mul_one]
          rw [show q + α = p + β by rw [add_comm q α, hαβ, add_comm]]
  exact mul_right_cancel₀ (monGen_ne_zero R S (p + β)) hcancel

/-- **Roitman, Lemma 2.5 / Lemma 3.2(6)** (pp. 190, 193): a maximal common divisor in `𝒜(R; S)`
of two nonzero elements of `R` forces one in `R`. -/
theorem exists_isMCD_of_step (hS : ∀ s : S, ¬ IsUnit (s : R)) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    {m : Step R S} (hm : IsMCD (stepHom R S a) (stepHom R S b) m) :
    ∃ n : R, IsMCD a b n := by
  obtain ⟨hm0, ⟨za, hza⟩, ⟨zb, hzb⟩, hmax⟩ := hm
  have hval : ∀ {x y : Step R S}, x * y = stepHom R S a →
      (x : StepFrac R S) * (y : StepFrac R S) = baseHom R S a := by
    intro x y h
    exact congrArg Subtype.val h
  have hdza : (m : StepFrac R S) * (za : StepFrac R S) = baseHom R S a :=
    congrArg Subtype.val hza.symm
  have hdzb : (m : StepFrac R S) * (zb : StepFrac R S) = baseHom R S b :=
    congrArg Subtype.val hzb.symm
  obtain ⟨p, q, c₁, hc₁, hshape⟩ := exists_shape_of_dvd_baseHom m.property za.property ha hdza
  set c₀ : R := c₁ * shiftCoef R S p q with hc₀
  have hdvda : c₀ ∣ a := shiftCoef_mul_dvd hc₁ hshape ha za.property hdza
  have hdvdb : c₀ ∣ b := shiftCoef_mul_dvd hc₁ hshape hb zb.property hdzb
  have hc₀0 : c₀ ≠ 0 := by
    rintro h0
    rw [h0] at hdvda
    exact ha (zero_dvd_iff.mp hdvda)
  obtain ⟨z, hz, hdz⟩ := dvd_baseHom_shiftCoef hshape
  have hmdvd : m ∣ stepHom R S c₀ := ⟨⟨z, hz⟩, Subtype.ext hdz.symm⟩
  have hstep0 : stepHom R S c₀ ≠ 0 := fun h ↦ hc₀0 (by
    simpa using (stepHom_injective R S) (by rw [h, map_zero]))
  have hassoc : Associated m (stepHom R S c₀) :=
    hmax _ hstep0 (map_dvd _ hdvda) (map_dvd _ hdvdb) hmdvd
  refine ⟨c₀, hc₀0, hdvda, hdvdb, fun t ht0 hta htb hct ↦ ?_⟩
  have hstept0 : stepHom R S t ≠ 0 := fun h ↦ ht0 (by
    simpa using (stepHom_injective R S) (by rw [h, map_zero]))
  have hassoct : Associated m (stepHom R S t) :=
    hmax _ hstept0 (map_dvd _ hta) (map_dvd _ htb) (hmdvd.trans (map_dvd _ hct))
  obtain ⟨u, hu⟩ := hassoc.symm.trans hassoct
  obtain ⟨r, hr, hru⟩ := exists_stepHom_of_isUnit hS (x := (u : Step R S)) u.isUnit
  obtain ⟨ur, hur⟩ := hr
  refine ⟨ur, ?_⟩
  refine stepHom_injective R S ?_
  rw [map_mul, hur, ← hru, hu]

end StepMCD


/-! ## Roitman's Theorem 3.3(6)–(7): maximal common divisors descend from `𝒜^∞(R)` to `R` -/

section ColimitMCD

variable (R : Type u) [CommRing R] [IsDomain R]

theorem exists_stageMap_of_isUnit {k l : ℕ} (h : k ≤ l) {u : Stage R l} (hu : IsUnit u) :
    ∃ v : Stage R k, IsUnit v ∧ stageMap R k l h v = u := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨u, hu, by simp [stageMap_self]⟩
  | succ l hkl ih =>
    obtain ⟨w, hw, hwe⟩ :=
      exists_stepHom_of_isUnit (S := Red (Stage R l)) (fun s ↦ not_isUnit_of_mem_red s.property) hu
    obtain ⟨v, hv, hve⟩ := ih hw
    refine ⟨v, hv, ?_⟩
    rw [stageMap_succ R k l hkl (by omega), RingHom.comp_apply, hve]
    exact hwe.symm

/-- Every unit of `𝒜^∞(R)` already comes from a unit of any prescribed stage. -/
theorem exists_ofStage_isUnit (k : ℕ) {u : AtomicClosure R} (hu : IsUnit u) :
    ∃ v : Stage R k, IsUnit v ∧ ofStage R k v = u := by
  obtain ⟨l, u₀, hu₀⟩ := exists_of R u
  have hu₀u : IsUnit u₀ := (isUnit_ofStage_iff R l u₀).mp (hu₀ ▸ hu)
  have hkL : k ≤ max k l := le_max_left k l
  have hlL : l ≤ max k l := le_max_right k l
  obtain ⟨v, hv, hve⟩ :=
    exists_stageMap_of_isUnit R hkL ((isUnit_stageMap_iff R hlL u₀).mpr hu₀u)
  refine ⟨v, hv, ?_⟩
  rw [← hu₀, ← ofStage_stageMap R k (max k l) hkL, hve, ofStage_stageMap]

/-- An MCD in `𝒜^∞(R)` of two elements of `R` descends to an MCD at some finite stage. -/
theorem exists_isMCD_stage {a b : Stage R 0}
    {m : AtomicClosure R} (hm : IsMCD (ofStage R 0 a) (ofStage R 0 b) m) :
    ∃ (k : ℕ) (x : Stage R k),
      IsMCD (stageMap R 0 k (Nat.zero_le k) a) (stageMap R 0 k (Nat.zero_le k) b) x := by
  obtain ⟨hm0, ⟨za, hza⟩, ⟨zb, hzb⟩, hmax⟩ := hm
  obtain ⟨n, x₀, hx₀⟩ := exists_of R m
  obtain ⟨i, z₁, hz₁⟩ := exists_of R za
  obtain ⟨j, w₁, hw₁⟩ := exists_of R zb
  set k := max n (max i j) with hk
  have hnk : n ≤ k := le_max_left _ _
  have hik : i ≤ k := (le_max_left i j).trans (le_max_right _ _)
  have hjk : j ≤ k := (le_max_right i j).trans (le_max_right _ _)
  have h0k : 0 ≤ k := Nat.zero_le k
  set X := stageMap R n k hnk x₀ with hX
  set A := stageMap R 0 k h0k a with hA
  set B := stageMap R 0 k h0k b with hB
  have hoX : ofStage R k X = m := by rw [hX, ofStage_stageMap, hx₀]
  have hoA : ofStage R k A = ofStage R 0 a := by rw [hA, ofStage_stageMap]
  have hoB : ofStage R k B = ofStage R 0 b := by rw [hB, ofStage_stageMap]
  have hXA : X * stageMap R i k hik z₁ = A := by
    refine ofStage_injective R k ?_
    rw [map_mul, hoX, hoA, ofStage_stageMap, hz₁, ← hza]
  have hXB : X * stageMap R j k hjk w₁ = B := by
    refine ofStage_injective R k ?_
    rw [map_mul, hoX, hoB, ofStage_stageMap, hw₁, ← hzb]
  refine ⟨k, X, ?_, ⟨_, hXA.symm⟩, ⟨_, hXB.symm⟩, fun t ht0 hta htb hXt ↦ ?_⟩
  · intro h0
    exact hm0 (by rw [← hoX, h0, map_zero])
  · have hot0 : ofStage R k t ≠ 0 := fun h ↦ ht0 (ofStage_injective R k (by rw [h, map_zero]))
    have hassoc : Associated m (ofStage R k t) := by
      refine hmax _ hot0 ?_ ?_ ?_
      · rw [← hoA]; exact map_dvd _ hta
      · rw [← hoB]; exact map_dvd _ htb
      · rw [← hoX]; exact map_dvd _ hXt
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨v, hv, hve⟩ := exists_ofStage_isUnit R k u.isUnit
    obtain ⟨uv, huv⟩ := hv
    refine ⟨uv, ?_⟩
    refine ofStage_injective R k ?_
    rw [map_mul, hoX, huv, hve, hu]

/-- Descending the tower one step at a time. -/
theorem exists_isMCD_zero_of_stage (k : ℕ) {a b : Stage R 0} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∃ x : Stage R k,
      IsMCD (stageMap R 0 k (Nat.zero_le k) a) (stageMap R 0 k (Nat.zero_le k) b) x) :
    ∃ n : Stage R 0, IsMCD a b n := by
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := h
    rw [stageMap_self] at hx
    exact ⟨x, hx⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := h
    rw [stageMap_succ R 0 k (Nat.zero_le k) (Nat.zero_le _), RingHom.comp_apply,
      RingHom.comp_apply] at hx
    have ha' : stageMap R 0 k (Nat.zero_le k) a ≠ 0 := fun h0 ↦
      ha (stageMap_injective R 0 k _ (by rw [h0, map_zero]))
    have hb' : stageMap R 0 k (Nat.zero_le k) b ≠ 0 := fun h0 ↦
      hb (stageMap_injective R 0 k _ (by rw [h0, map_zero]))
    exact ih ⟨_, exists_isMCD_of_step (S := Red (Stage R k))
      (fun s ↦ not_isUnit_of_mem_red s.property) ha' hb' hx |>.choose_spec⟩

/-- **Roitman, Theorem 3.3(6)–(7)** (p. 194): if two nonzero elements of `R` have a maximal
common divisor in `𝒜^∞(R)`, they already have one in `R`.  In particular, if `𝒜^∞(R)` is a weak
GCD domain then so is `R`. -/
theorem exists_isMCD_of_atomicClosure {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    {m : AtomicClosure R} (hm : IsMCD (toAtomicClosure R a) (toAtomicClosure R b) m) :
    ∃ n : R, IsMCD a b n := by
  obtain ⟨k, x, hx⟩ := exists_isMCD_stage R (a := a) (b := b) hm
  exact exists_isMCD_zero_of_stage R k ha hb ⟨x, hx⟩

end ColimitMCD

end Roitman
end DartLean
