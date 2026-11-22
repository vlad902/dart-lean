module

public import DartLean.Slop.ChainConditions.GoldieDimension
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

@[expose] public section

namespace DartLean

universe u

open Polynomial

/-! # Shock's theorem: uniform dimension is unchanged by adjoining an indeterminate

R. C. Shock, *Polynomial rings over finite dimensional rings*, Pacific J. Math. **42** (1972)
251–257 — Lemma 2.1, Propositions 2.2, 2.4, 2.5.  Shock works with *right* ideals of a possibly
non-unital ring; this file is the mirror image (left ideals, unital `Ring`), matching this repo's
left-handed convention.

The chain of results is:

* `Shock.EqAnn p` — every nonzero coefficient of `p` has the same **left** annihilator.
* `Shock.exists_eqAnn` (Shock Prop. 2.2) — for every `p ≠ 0` there is `b : R` with `C b * p ≠ 0`
  and `EqAnn (C b * p)`.  The proof is a descent on `p.support.card`.
* `Shock.mul_eq_zero_iff` (Shock Lemma 2.3) — for `EqAnn p` with a distinguished nonzero
  coefficient `p.coeff i₀`, `m * p = 0 ↔ ∀ j, m.coeff j * p.coeff i₀ = 0`.
* `Shock.isUniformSubmodule_polyIdeal` (Shock Prop. 2.4) — `K` uniform ⟹ `K[X]` uniform.
* `Shock.isEssential_polyIdeal` (Shock's remark before Prop. 2.5) — `K` essential ⟹ `K[X]`
  essential.
* `Shock.hasFiniteUniformDimension_polynomial` (Shock Prop. 2.5) — `R` has finite left uniform
  dimension iff `R[X]` does.

The transfer map is `Shock.polyIdeal K = {f | ∀ i, f.coeff i ∈ K}`, the left ideal of `R[X]` of
polynomials with all coefficients in the left ideal `K` of `R`.
-/

namespace Shock

variable {R : Type u} [Ring R]

/-! ### The coefficientwise transfer `K ↦ K[X]` -/

/-- `polyIdeal K`, written `K[X]` in the informal literature: the polynomials all of whose
coefficients lie in the left ideal `K`.  It is a left ideal of `R[X]` because a coefficient of
`g * f` is a sum of terms `g.coeff a * f.coeff b` with `f.coeff b ∈ K`. -/
def polyIdeal (K : Submodule R R) : Submodule R[X] R[X] where
  carrier := {f | ∀ i, f.coeff i ∈ K}
  add_mem' {f g} hf hg i := by simpa using K.add_mem (hf i) (hg i)
  zero_mem' i := by simp
  smul_mem' g f hf i := by
    rw [smul_eq_mul, coeff_mul]
    refine Submodule.sum_mem _ fun x _ => ?_
    exact K.smul_mem (g.coeff x.1) (hf x.2)

@[simp] theorem mem_polyIdeal {K : Submodule R R} {f : R[X]} :
    f ∈ polyIdeal K ↔ ∀ i, f.coeff i ∈ K := Iff.rfl

theorem polyIdeal_mono {K L : Submodule R R} (h : K ≤ L) : polyIdeal K ≤ polyIdeal L :=
  fun _ hf i => h (hf i)

theorem polyIdeal_top : polyIdeal (⊤ : Submodule R R) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ => Submodule.mem_top

theorem polyIdeal_eq_bot_iff {K : Submodule R R} : polyIdeal K = ⊥ ↔ K = ⊥ := by
  constructor
  · intro h
    refine le_bot_iff.mp fun a ha => ?_
    have : (C a : R[X]) ∈ polyIdeal K := by
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · simpa using ha
      · simp [coeff_C, hi]
    have := h ▸ this
    simpa [Polynomial.C_eq_zero] using this
  · rintro rfl
    refine le_bot_iff.mp fun f hf => ?_
    ext i
    simpa using hf i

theorem polyIdeal_ne_bot {K : Submodule R R} (h : K ≠ ⊥) : polyIdeal K ≠ ⊥ :=
  fun hc => h (polyIdeal_eq_bot_iff.mp hc)

theorem disjoint_polyIdeal {K L : Submodule R R} (h : Disjoint K L) :
    Disjoint (polyIdeal K) (polyIdeal L) := by
  rw [disjoint_iff] at h ⊢
  refine le_bot_iff.mp fun f hf => ?_
  ext i
  have : f.coeff i ∈ K ⊓ L := ⟨hf.1 i, hf.2 i⟩
  rw [h] at this
  simpa using this

/-- `polyIdeal` turns a sum of left ideals into the sum of the images: a polynomial with all
coefficients in `K ⊔ L` splits monomial by monomial. -/
theorem polyIdeal_sup (K L : Submodule R R) :
    polyIdeal (K ⊔ L) = polyIdeal K ⊔ polyIdeal L := by
  refine le_antisymm (fun f hf => ?_) (sup_le (polyIdeal_mono le_sup_left)
    (polyIdeal_mono le_sup_right))
  have hmono : ∀ (i : ℕ) (a : R), a ∈ K ⊔ L →
      (monomial i a : R[X]) ∈ polyIdeal K ⊔ polyIdeal L := by
    intro i a ha
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
    rw [show (monomial i (u + v) : R[X]) = monomial i u + monomial i v by simp]
    refine Submodule.add_mem_sup ?_ ?_ <;> intro j <;>
      simp only [coeff_monomial, Finsupp.single_apply] <;> split <;> simp [hu, hv]
  rw [f.as_sum_support]
  exact Submodule.sum_mem _ fun i hi => hmono i (f.coeff i) (hf i)

/-! ### Equal annihilators of the coefficients (Shock Lemma 2.1 / Prop. 2.2) -/

/-- All the nonzero coefficients of `p` have the same **left** annihilator. -/
def EqAnn (p : R[X]) : Prop :=
  ∀ i j : ℕ, p.coeff i ≠ 0 → p.coeff j ≠ 0 → ∀ y : R, y * p.coeff i = 0 → y * p.coeff j = 0

theorem EqAnn.iff {p : R[X]} (h : EqAnn p) {i j : ℕ} (hi : p.coeff i ≠ 0) (hj : p.coeff j ≠ 0)
    (y : R) : y * p.coeff i = 0 ↔ y * p.coeff j = 0 :=
  ⟨h i j hi hj y, h j i hj hi y⟩

theorem EqAnn.C_mul {p : R[X]} (h : EqAnn p) (b : R) : EqAnn (C b * p) := by
  intro i j hi hj y hy
  rw [coeff_C_mul] at hi hj hy ⊢
  have hi' : p.coeff i ≠ 0 := fun hc => hi (by rw [hc, mul_zero])
  have hj' : p.coeff j ≠ 0 := fun hc => hj (by rw [hc, mul_zero])
  rw [← mul_assoc] at hy ⊢
  exact h i j hi' hj' _ hy

/-- A polynomial whose nonzero coefficients all occur among those of an `EqAnn` polynomial is
itself `EqAnn`. -/
theorem eqAnn_of_coeff_eq {p q : R[X]} (h : EqAnn p)
    (hq : ∀ i, q.coeff i ≠ 0 → ∃ j, p.coeff j ≠ 0 ∧ q.coeff i = p.coeff j) : EqAnn q := by
  intro i j hi hj y hy
  obtain ⟨i', hi', hei⟩ := hq i hi
  obtain ⟨j', hj', hej⟩ := hq j hj
  rw [hej]
  rw [hei] at hy
  exact h i' j' hi' hj' y hy

theorem EqAnn.X_pow_mul {p : R[X]} (h : EqAnn p) (k : ℕ) : EqAnn (X ^ k * p) := by
  refine eqAnn_of_coeff_eq h fun i hi => ⟨i - k, ?_, ?_⟩
  · rw [coeff_X_pow_mul'] at hi
    by_cases hki : k ≤ i
    · simpa [hki] using hi
    · simp [hki] at hi
  · rw [coeff_X_pow_mul'] at hi ⊢
    by_cases hki : k ≤ i
    · simp [hki]
    · simp [hki] at hi

/-- **Shock, Proposition 2.2** (left-handed form).  For every nonzero `p : R[X]` there is
`b : R` such that `C b * p ≠ 0` and all nonzero coefficients of `C b * p` have the same left
annihilator.

The proof is Shock's Lemma 2.1 run as a descent on the number of nonzero coefficients: if two
coefficients `p.coeff i`, `p.coeff j` have different left annihilators, pick `y` killing one but
not the other; then `C y * p` is still nonzero but has strictly fewer nonzero coefficients. -/
theorem exists_eqAnn : ∀ (p : R[X]), p ≠ 0 → ∃ b : R, C b * p ≠ 0 ∧ EqAnn (C b * p) := by
  intro p
  induction hn : p.support.card using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  intro hp
  by_cases hEq : EqAnn p
  · exact ⟨1, by simpa using hp, by simpa using hEq⟩
  · rw [EqAnn] at hEq
    push Not at hEq
    obtain ⟨i, j, hi, hj, y, hy, hy'⟩ := hEq
    -- `C y * p` is nonzero (coefficient `j`) but loses coefficient `i`
    have hne : (C y * p) ≠ 0 := fun hc => hy' (by
      have := congrArg (fun q => q.coeff j) hc
      simpa [coeff_C_mul] using this)
    have hsub : (C y * p).support ⊆ p.support := by
      intro k hk
      rw [mem_support_iff] at hk ⊢
      rw [coeff_C_mul] at hk
      exact fun hc => hk (by rw [hc, mul_zero])
    have hlt : (C y * p).support.card < n := by
      subst hn
      refine Finset.card_lt_card ⟨hsub, fun hc => ?_⟩
      have : i ∈ (C y * p).support := hc (mem_support_iff.mpr hi)
      rw [mem_support_iff, coeff_C_mul] at this
      exact this hy
    obtain ⟨b, hb0, hbEq⟩ := ih _ hlt (C y * p) rfl hne
    refine ⟨b * y, ?_, ?_⟩ <;> rw [map_mul, mul_assoc]
    · exact hb0
    · exact hbEq

/-! ### Shock Lemma 2.3 -/

/-- **Shock, Lemma 2.3** (left-handed form).  If all nonzero coefficients of `p` share a left
annihilator and `p.coeff i₀ ≠ 0`, then `m * p = 0` is equivalent to the single family of
conditions `m.coeff j * p.coeff i₀ = 0`. -/
theorem mul_eq_zero_iff {p : R[X]} (hp : EqAnn p) {i₀ : ℕ} (hi₀ : p.coeff i₀ ≠ 0) (m : R[X]) :
    m * p = 0 ↔ ∀ j, m.coeff j * p.coeff i₀ = 0 := by
  constructor
  · intro hm
    -- first prove it at the trailing index `k`, by strong induction on `j`
    set k := p.natTrailingDegree with hk
    have hpk : p.coeff k ≠ 0 := by
      rw [hk]
      exact Polynomial.trailingCoeff_ne_zero.mpr (fun hc => hi₀ (by rw [hc]; simp))
    have hlow : ∀ b : ℕ, b < k → p.coeff b = 0 := fun b hb =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hb
    have key : ∀ j, m.coeff j * p.coeff k = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        have hcoef : (m * p).coeff (j + k) = 0 := by rw [hm]; simp
        rw [coeff_mul] at hcoef
        rw [Finset.sum_eq_single (⟨j, k⟩ : ℕ × ℕ)] at hcoef
        · exact hcoef
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          rcases lt_or_ge b k with hbk | hbk
          · rw [hlow b hbk, mul_zero]
          · have hane : a ≠ j := by
              rintro rfl
              exact hne (Prod.ext rfl (by omega))
            have haj : a < j := by omega
            by_cases hpb : p.coeff b = 0
            · rw [hpb, mul_zero]
            · exact hp k b hpk hpb _ (ihj a haj)
        · intro hcon
          exact absurd (Finset.mem_antidiagonal.mpr (show (j, k).1 + (j, k).2 = j + k from rfl))
            hcon
    intro j
    exact hp k i₀ hpk hi₀ _ (key j)
  · intro hm
    ext n
    rw [coeff_mul, coeff_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hpx : p.coeff x.2 = 0
    · rw [hpx, mul_zero]
    · exact hp i₀ x.2 hi₀ hpx _ (hm x.1)

/-- Two `EqAnn` polynomials whose distinguished nonzero coefficients have the same left
annihilator are annihilated on the left by exactly the same polynomials. -/
theorem mul_eq_zero_congr {p q : R[X]} (hp : EqAnn p) (hq : EqAnn q) {i₀ j₀ : ℕ}
    (hi₀ : p.coeff i₀ ≠ 0) (hj₀ : q.coeff j₀ ≠ 0)
    (hann : ∀ y : R, y * p.coeff i₀ = 0 ↔ y * q.coeff j₀ = 0) (m : R[X]) :
    m * p = 0 ↔ m * q = 0 := by
  rw [mul_eq_zero_iff hp hi₀, mul_eq_zero_iff hq hj₀]
  exact forall_congr' fun j => hann _

/-! ### Shock Proposition 2.4: `K` uniform ⟹ `K[X]` uniform -/

/-- Elementwise form of uniformity: two nonzero elements of a uniform left ideal have a nonzero
common left multiple. -/
theorem exists_common_left_multiple {K : Submodule R R} (hK : IsUniformSubmodule K)
    {a b : R} (ha : a ∈ K) (hb : b ∈ K) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ y z : R, y * a = z * b ∧ y * a ≠ 0 := by
  have h1 : Submodule.span R {a} ≤ K := Submodule.span_le.mpr (by simpa using ha)
  have h2 : Submodule.span R {b} ≤ K := Submodule.span_le.mpr (by simpa using hb)
  have hne1 : Submodule.span R {a} ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using ha0
  have hne2 : Submodule.span R {b} ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hb0
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp (hK.2 _ _ h1 h2 hne1 hne2)
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hc.1
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hc.2
  refine ⟨y, z, ?_, ?_⟩
  · rw [← smul_eq_mul, ← smul_eq_mul, hy, hz]
  · rw [← smul_eq_mul, hy]; exact hc0

/-- The engine of Shock Proposition 2.4, as a descent on `p.natDegree + q.natDegree`.

If `p` and `q` are nonzero elements of `K[X]` whose coefficients have equal left annihilators
(`EqAnn`), then `R[X]p` and `R[X]q` cannot be disjoint.  The descent step replaces `q` by the
lower-degree `h = y·X^{n-k}·p − z·q`, where `y·(lead p) = z·(lead q) ≠ 0` comes from uniformity
of `K`. -/
theorem not_disjoint_span_of_eqAnn {K : Submodule R R} (hK : IsUniformSubmodule K) :
    ∀ N : ℕ, ∀ p q : R[X], p ∈ polyIdeal K → q ∈ polyIdeal K → p ≠ 0 → q ≠ 0 →
      EqAnn p → EqAnn q → p.natDegree + q.natDegree ≤ N →
      ¬ Disjoint (Submodule.span R[X] {p}) (Submodule.span R[X] {q}) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  -- the asymmetric core, assuming `deg p ≤ deg q`
  have core : ∀ p q : R[X], p ∈ polyIdeal K → q ∈ polyIdeal K → p ≠ 0 → q ≠ 0 →
      EqAnn p → EqAnn q → p.natDegree ≤ q.natDegree → p.natDegree + q.natDegree ≤ N →
      ¬ Disjoint (Submodule.span R[X] {p}) (Submodule.span R[X] {q}) := by
    intro p q hpK hqK hp0 hq0 hpE hqE hkn hsum hdisj
    set k := p.natDegree with hk
    set n := q.natDegree with hn
    have hak : p.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hbn : q.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    obtain ⟨y, z, hyz, hc0⟩ := exists_common_left_multiple hK (hpK k) (hqK n) hak hbn
    set P : R[X] := C y * (X ^ (n - k) * p) with hP
    set Q : R[X] := C z * q with hQ
    -- coefficients at the top degree `n`
    have hPn : P.coeff n = y * p.coeff k := by
      rw [hP, coeff_C_mul, coeff_X_pow_mul']
      simp only [Nat.sub_le, ite_true]
      congr 2
      omega
    have hQn : Q.coeff n = z * q.coeff n := by rw [hQ, coeff_C_mul]
    have hPQn : P.coeff n = Q.coeff n := by rw [hPn, hQn, hyz]
    have hPn0 : P.coeff n ≠ 0 := by rw [hPn]; exact hc0
    -- membership and `EqAnn`
    have hPmem : P ∈ Submodule.span R[X] {p} :=
      Submodule.mem_span_singleton.mpr ⟨C y * X ^ (n - k), by rw [smul_eq_mul, hP, mul_assoc]⟩
    have hQmem : Q ∈ Submodule.span R[X] {q} :=
      Submodule.mem_span_singleton.mpr ⟨C z, by rw [smul_eq_mul, hQ]⟩
    have hPK : P ∈ polyIdeal K := by
      rw [hP, ← mul_assoc, ← smul_eq_mul]; exact (polyIdeal K).smul_mem _ hpK
    have hQK : Q ∈ polyIdeal K := by
      rw [hQ, ← smul_eq_mul]; exact (polyIdeal K).smul_mem _ hqK
    have hPE : EqAnn P := (hpE.X_pow_mul (n - k)).C_mul y
    have hQE : EqAnn Q := hqE.C_mul z
    -- degrees
    have hPhigh : ∀ i, n < i → P.coeff i = 0 := by
      intro i hi
      rw [hP, coeff_C_mul, coeff_X_pow_mul']
      by_cases hle : n - k ≤ i
      · simp only [hle, ite_true]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · simp only [hle, ite_false, mul_zero]
    have hQhigh : ∀ i, n < i → Q.coeff i = 0 := by
      intro i hi
      rw [hQ, coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hi, mul_zero]
    -- the descent polynomial
    set h : R[X] := P - Q with hh
    have hhK : h ∈ polyIdeal K := (polyIdeal K).sub_mem hPK hQK
    have hhn : h.coeff n = 0 := by rw [hh, Polynomial.coeff_sub, hPQn, sub_self]
    have hhhigh : ∀ i, n < i → h.coeff i = 0 := by
      intro i hi
      rw [hh, Polynomial.coeff_sub, hPhigh i hi, hQhigh i hi, sub_zero]
    have hh0 : h ≠ 0 := by
      intro hc
      have hPQ : P = Q := by rwa [hh, sub_eq_zero] at hc
      have : P ∈ Submodule.span R[X] {p} ⊓ Submodule.span R[X] {q} :=
        ⟨hPmem, hPQ ▸ hQmem⟩
      rw [disjoint_iff.mp hdisj] at this
      have hP0 : P = 0 := (Submodule.mem_bot _).mp this
      exact hPn0 (by rw [hP0]; simp)
    have hhdeg : h.natDegree < n := by
      have hle : h.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhhigh
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact absurd (show h.coeff h.natDegree = 0 by rw [heq]; exact hhn)
          (Polynomial.leadingCoeff_ne_zero.mpr hh0)
    -- improve `h` to have equal annihilators, then apply the inductive hypothesis
    obtain ⟨b, hb0, hbE⟩ := exists_eqAnn h hh0
    set h' : R[X] := C b * h with hh'
    have hh'K : h' ∈ polyIdeal K := by
      rw [hh', ← smul_eq_mul]; exact (polyIdeal K).smul_mem _ hhK
    have hh'deg : h'.natDegree ≤ h.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [hh', coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hi, mul_zero]
    have hnd : ¬ Disjoint (Submodule.span R[X] {p}) (Submodule.span R[X] {h'}) :=
      ih (k + h'.natDegree) (by omega) p h' hpK hh'K hp0 hb0 hpE hbE le_rfl
    rw [Submodule.disjoint_def] at hnd
    push Not at hnd
    obtain ⟨w, hwp, hwh, hw0⟩ := hnd
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hwp
    obtain ⟨m', hm'⟩ := Submodule.mem_span_singleton.mp hwh
    set m : R[X] := m' * C b with hm
    rw [smul_eq_mul] at hg hm'
    have hmh : m * h = w := by rw [hm, mul_assoc, ← hh']; exact hm'
    have hgp : g * p = w := hg
    -- `m * Q` is a nonzero element of both spans
    have hkey : m * P = 0 ↔ m * Q = 0 :=
      mul_eq_zero_congr hPE hQE hPn0 (hPQn ▸ hPn0) (fun _ => by rw [hPQn]) m
    have hmQ0 : m * Q ≠ 0 := by
      intro hc
      have hmP : m * P = 0 := hkey.mpr hc
      have : m * h = 0 := by rw [hh, mul_sub, hmP, hc, sub_zero]
      exact hw0 (hmh ▸ this)
    refine hmQ0 ?_
    have hmem1 : m * Q ∈ Submodule.span R[X] {q} :=
      Submodule.mem_span_singleton.mpr ⟨m * C z, by rw [smul_eq_mul, hQ, mul_assoc]⟩
    have hmem2 : m * Q ∈ Submodule.span R[X] {p} := by
      have h2 : m * P = m * (C y * X ^ (n - k)) * p := by rw [hP]; simp only [mul_assoc]
      have h1 : m * P - m * Q = w := by rw [← mul_sub, ← hh]; exact hmh
      have key : m * Q = (m * (C y * X ^ (n - k)) - g) * p := by
        rw [sub_mul, ← h2, hgp, ← h1]
        abel
      exact Submodule.mem_span_singleton.mpr ⟨_, by rw [smul_eq_mul]; exact key.symm⟩
    have := (Submodule.disjoint_def.mp hdisj) _ hmem2 hmem1
    exact this
  intro p q hpK hqK hp0 hq0 hpE hqE hsum
  rcases le_total p.natDegree q.natDegree with hle | hle
  · exact core p q hpK hqK hp0 hq0 hpE hqE hle hsum
  · intro hdisj
    exact core q p hqK hpK hq0 hp0 hqE hpE hle (by omega) hdisj.symm

/-- **Shock, Proposition 2.4.**  If `K` is a uniform left ideal of `R`, then `K[X]` is a uniform
left ideal of `R[X]`. -/
theorem isUniformSubmodule_polyIdeal {K : Submodule R R} (hK : IsUniformSubmodule K) :
    IsUniformSubmodule (polyIdeal K) := by
  refine ⟨polyIdeal_ne_bot hK.ne_bot, fun A B hA hB hA0 hB0 hcon => ?_⟩
  obtain ⟨p, hpA, hp0⟩ := (Submodule.ne_bot_iff _).mp hA0
  obtain ⟨q, hqB, hq0⟩ := (Submodule.ne_bot_iff _).mp hB0
  obtain ⟨a, ha0, haE⟩ := exists_eqAnn p hp0
  obtain ⟨b, hb0, hbE⟩ := exists_eqAnn q hq0
  have hmemA : C a * p ∈ polyIdeal K := by
    rw [← smul_eq_mul]; exact (polyIdeal K).smul_mem _ (hA hpA)
  have hmemB : C b * q ∈ polyIdeal K := by
    rw [← smul_eq_mul]; exact (polyIdeal K).smul_mem _ (hB hqB)
  refine not_disjoint_span_of_eqAnn hK (((C a * p).natDegree) + ((C b * q).natDegree))
    (C a * p) (C b * q) hmemA hmemB ha0 hb0 haE hbE le_rfl ?_
  refine disjoint_iff.mpr (le_bot_iff.mp ?_)
  rw [← hcon]
  refine le_inf (inf_le_left.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    (inf_le_right.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · rw [← smul_eq_mul]; exact A.smul_mem _ hpA
  · rw [← smul_eq_mul]; exact B.smul_mem _ hqB

/-! ### Shock Proposition 2.5: essentiality and the dimension identity -/

/-- The remark preceding Shock's Proposition 2.5 (left-handed form).  If `E` is an essential left
ideal and `p ≠ 0`, some left multiple `C b * p` is nonzero and has **all** its coefficients in
`E`.

Descent on the number of coefficients of `p` that are outside `E`: a coefficient `p.coeff i₀ ∉ E`
gives, by essentiality, a `d` with `0 ≠ d * p.coeff i₀ ∈ E`; multiplying by `C d` moves `i₀` into
`E` and — because `E` is a *left* ideal — moves nothing out of it. -/
theorem exists_smul_coeff_mem_of_isEssential {E : Submodule R R} (hE : IsEssential E) :
    ∀ p : R[X], p ≠ 0 → ∃ b : R, C b * p ≠ 0 ∧ ∀ i, (C b * p).coeff i ∈ E := by
  classical
  intro p
  induction hn : (p.support.filter fun i => p.coeff i ∉ E).card using Nat.strong_induction_on
    generalizing p with
  | _ n ih =>
  intro hp
  by_cases hall : ∀ i, p.coeff i ∈ E
  · exact ⟨1, by simpa using hp, by simpa using hall⟩
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hc0 : p.coeff i₀ ≠ 0 := fun hc => hi₀ (by rw [hc]; exact E.zero_mem)
    -- essentiality supplies `d` with `0 ≠ d * p.coeff i₀ ∈ E`
    obtain ⟨c, hcmem, hcne⟩ := (Submodule.ne_bot_iff _).mp
      (hE (Submodule.span R {p.coeff i₀}) (by simpa [Submodule.span_singleton_eq_bot] using hc0))
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hcmem.2
    rw [smul_eq_mul] at hd
    have hdE : d * p.coeff i₀ ∈ E := hd ▸ hcmem.1
    have hd0 : d * p.coeff i₀ ≠ 0 := hd ▸ hcne
    -- `C d * p` is nonzero, and its "bad" coefficient set is strictly smaller
    have hne : C d * p ≠ 0 := fun hc => hd0 (by
      have := congrArg (fun q => q.coeff i₀) hc
      simpa [coeff_C_mul] using this)
    have hsub : ((C d * p).support.filter fun i => (C d * p).coeff i ∉ E) ⊆
        (p.support.filter fun i => p.coeff i ∉ E) := by
      intro i hi
      rw [Finset.mem_filter, mem_support_iff, coeff_C_mul] at hi
      rw [Finset.mem_filter, mem_support_iff]
      refine ⟨fun hc => hi.1 (by rw [hc, mul_zero]), fun hc => hi.2 (E.smul_mem d hc)⟩
    have hlt : ((C d * p).support.filter fun i => (C d * p).coeff i ∉ E).card < n := by
      subst hn
      refine Finset.card_lt_card ⟨hsub, fun hc => ?_⟩
      have : i₀ ∈ (C d * p).support.filter fun i => (C d * p).coeff i ∉ E :=
        hc (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc0, hi₀⟩)
      rw [Finset.mem_filter, coeff_C_mul] at this
      exact this.2 hdE
    obtain ⟨b, hb0, hbE⟩ := ih _ hlt (C d * p) rfl hne
    refine ⟨b * d, ?_, ?_⟩ <;> rw [map_mul, mul_assoc]
    · exact hb0
    · exact hbE

/-- **Shock, Proposition 2.5** (essentiality half).  `E` essential in `R` ⟹ `E[X]` essential in
`R[X]`. -/
theorem isEssential_polyIdeal {E : Submodule R R} (hE : IsEssential E) :
    IsEssential (polyIdeal E) := by
  intro A hA hcon
  obtain ⟨p, hpA, hp0⟩ := (Submodule.ne_bot_iff _).mp hA
  obtain ⟨b, hb0, hbE⟩ := exists_smul_coeff_mem_of_isEssential hE p hp0
  have hmem : C b * p ∈ polyIdeal E ⊓ A := by
    refine ⟨hbE, ?_⟩
    rw [← smul_eq_mul]
    exact A.smul_mem _ hpA
  rw [hcon] at hmem
  exact hb0 ((Submodule.mem_bot _).mp hmem)

/-- `polyIdeal` carries a finite internal direct sum of uniform left ideals to one of the same
length: Shock Prop. 2.4 for the summands, plus `polyIdeal_sup` / `disjoint_polyIdeal`. -/
theorem isUniformSum_polyIdeal : ∀ {n : ℕ} {E : Submodule R R}, IsUniformSum n E →
    IsUniformSum n (polyIdeal E) := by
  intro n
  induction n with
  | zero => intro E hE; rw [isUniformSum_zero_iff] at hE ⊢; rw [hE]; exact polyIdeal_eq_bot_iff.mpr rfl
  | succ n ih =>
    rintro E ⟨U, A, hU, hA, hdisj, rfl⟩
    exact ⟨polyIdeal U, polyIdeal A, isUniformSubmodule_polyIdeal hU, ih hA,
      disjoint_polyIdeal hdisj, polyIdeal_sup U A⟩

/-- **Shock, Proposition 2.5.**  If `R` has finite left uniform (Goldie) dimension, so does
`R[X]`.

Shock's Theorem 2.6 upgrades this by induction to `R[x₁, …, xₙ]` and then to countably many
indeterminates, and refines it to the equality `dim R = dim R[x]`; only the direction stated here
is needed for the `MP_12` metaproperty. -/
theorem hasFiniteUniformDimension_polynomial (h : HasFiniteUniformDimension R R) :
    HasFiniteUniformDimension R[X] R[X] := by
  obtain ⟨n, E, hE, hess⟩ := exists_isUniformSum_isEssential h
  exact hasFiniteUniformDimension_of_isUniformSum (isUniformSum_polyIdeal hE)
    (isEssential_polyIdeal hess)

/-- **Shock, Proposition 2.4 at `K = R`**: if `R` is a uniform left module over itself, so is
`R[X]`.  (`dim R = 1 ⟹ dim R[X] = 1`.) -/
theorem isUniformSubmodule_top_polynomial [Nontrivial R]
    (h : ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥) (I J : Ideal R[X])
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := by
  have htop : IsUniformSubmodule (⊤ : Submodule R R) :=
    ⟨top_ne_bot, fun K L _ _ hK hL => h K L hK hL⟩
  have := isUniformSubmodule_polyIdeal htop
  rw [polyIdeal_top] at this
  exact this.2 I J le_top le_top hI hJ

end Shock

end DartLean
