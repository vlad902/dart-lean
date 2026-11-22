module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-! # Helpers for Bezout (L) commutativity-type rules

* **Content-one lemma** (`BezoutCommutativityHelpers.content_one`): in a semicommutative ring
  (`a b = 0 ⟹ a x b = 0`), a polynomial `U = ∑ uᵢ xⁱ` with `∑ rᵢ uᵢ` acting as the identity on the
  coefficients of `G` and `U G = 0` forces `G = 0`.  Proved in a form relative to an element `c`
  (`c · (-) = 0` plays the role of passing to the semicommutative quotient `R / r(c)`), by
  induction on `deg G + deg U`.  Consequence: `armendariz_of_isBezout` (left Bezout ∧
  semicommutative ⟹ Armendariz).
* **McCoy fixed-point lemma** (`BezoutCommutativityHelpers.eq_zero_of_mccoy`): in a left McCoy
  ring, for an idempotent `e`, `a ∈ eR(1-e)`, `b ∈ (1-e)Re` and `p ∈ Re` with `p = p a b`, we
  have `p = 0`.
* **Bezout normal form + co-Hopfian** (`BezoutCommutativityHelpers.abelian_of_bezout_mccoy_coHopfian`):
  left Bezout ∧ left McCoy ∧ left co-Hopfian ⟹ Abelian.
-/

namespace DartLean

namespace BezoutCommutativityHelpers

open Polynomial

variable {R : Type*} [Ring R]

/-- Relative content-one lemma for semicommutative rings (induction on `n + m`). -/
theorem content_one_aux (hsc : ∀ a b : R, a * b = 0 → ∀ x : R, a * x * b = 0) (N : ℕ) :
    ∀ (n m : ℕ), n + m = N → ∀ (c : R) (u g r : ℕ → R),
      (∀ i, m < i → u i = 0) → (∀ j, n < j → c * g j = 0) →
      (∀ k, c * ∑ x ∈ Finset.antidiagonal k, u x.1 * g x.2 = 0) →
      (∀ j, c * ((∑ i ∈ Finset.range (m + 1), r i * u i) * g j) = c * g j) →
      ∀ j, c * g j = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n m hnm c u g r hu hg hconv he
  have hsc' : ∀ {c' : R} (x y : R), c' * y = 0 → c' * (x * y) = 0 := fun x y h => by
    rw [← mul_assoc]; exact hsc _ _ h x
  -- the top coefficient: `c u_m g_n = 0`
  have htop : c * (u m * g n) = 0 := by
    have := hconv (m + n)
    rw [Finset.mul_sum, Finset.sum_eq_single (m, n)] at this
    · exact this
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases lt_trichotomy i m with h | h | h
      · exact hsc' _ _ (hg j (by simp only at hij; omega))
      · exact absurd (Prod.ext h (by simp only at hij ⊢; omega)) hne
      · rw [hu i h, zero_mul, mul_zero]
    · intro h; exact absurd (by simp) h
  -- Step A: `c u_m g_j = 0` for all `j`
  have hA : ∀ j, c * (u m * g j) = 0 := by
    rcases n with _ | n
    · intro j
      rcases j with _ | j
      · exact htop
      · exact hsc' _ _ (hg _ (Nat.succ_pos _))
    · have key := ih (n + m) (by omega) n m rfl (c * u m) u g r hu ?_ ?_ ?_
      · intro j; rw [← mul_assoc]; exact key j
      · intro j hj
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
        · subst h; rw [mul_assoc]; exact htop
        · rw [mul_assoc]; exact hsc' _ _ (hg j h)
      · intro k; exact hsc _ _ (hconv k) _
      · intro j
        have h1 : c * ((∑ i ∈ Finset.range (m + 1), r i * u i) * g j - g j) = 0 := by
          rw [mul_sub, he j, sub_self]
        have h2 := hsc _ _ h1 (u m)
        rw [mul_sub, sub_eq_zero] at h2
        exact h2
  -- Step B: remove the top coefficient of `u`
  rcases m with _ | m
  · intro j
    rw [← he j, Finset.sum_range_one, mul_assoc]
    exact hsc' _ _ (hA j)
  · set u' := Function.update u (m + 1) 0 with hu'
    have hu'_of_ne : ∀ i, i ≠ m + 1 → u' i = u i := fun i hi => Function.update_of_ne hi _ _
    refine ih (n + m) (by omega) n m rfl c u' g r ?_ hg ?_ ?_
    · intro i hi
      rcases eq_or_ne i (m + 1) with h | h
      · rw [h, hu', Function.update_self]
      · rw [hu'_of_ne i h]; exact hu i (by omega)
    · intro k
      rw [← hconv k, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases eq_or_ne x.1 (m + 1) with h | h
      · rw [h, hu', Function.update_self, zero_mul, mul_zero, hA]
      · rw [hu'_of_ne _ h]
    · intro j
      have hsum : ∑ i ∈ Finset.range (m + 1), r i * u' i =
          ∑ i ∈ Finset.range (m + 1), r i * u i :=
        Finset.sum_congr rfl fun i hi => by
          rw [hu'_of_ne i (by simp at hi; omega)]
      rw [hsum, ← he j, Finset.sum_range_succ (n := m + 1), add_mul, mul_add, mul_assoc (r _),
        hsc' _ _ (hA j), add_zero]

/-- **Content-one lemma.**  In a semicommutative ring, if `U = ∑ uᵢ xⁱ` (`uᵢ = 0` for `i > m`)
satisfies `U G = 0` coefficientwise and `(∑_{i ≤ m} rᵢ uᵢ) gⱼ = gⱼ` for every `j`, where `G` has
finite support, then every `gⱼ = 0`. -/
theorem content_one (hsc : ∀ a b : R, a * b = 0 → ∀ x : R, a * x * b = 0) {n m : ℕ}
    (u g r : ℕ → R) (hu : ∀ i, m < i → u i = 0) (hg : ∀ j, n < j → g j = 0)
    (hconv : ∀ k, ∑ x ∈ Finset.antidiagonal k, u x.1 * g x.2 = 0)
    (he : ∀ j, (∑ i ∈ Finset.range (m + 1), r i * u i) * g j = g j) : ∀ j, g j = 0 := by
  have := content_one_aux hsc (n + m) n m rfl 1 u g r hu (by simpa using hg)
    (by simpa using hconv) (by simpa using he)
  simpa using this

/-- **Left Bezout ∧ semicommutative ⟹ Armendariz.** -/
theorem armendariz_of_isBezout [IsBezout R]
    (hsc : ∀ a b : R, a * b = 0 → ∀ x : R, a * x * b = 0) :
    ∀ f g : R[X], f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j = 0 := by
  classical
  intro f g hfg
  set m := f.natDegree
  let v : Fin (m + 1) → R := fun i => f.coeff i
  let I : Ideal R := Submodule.span R (Set.range v)
  have hIfg : I.FG := ⟨Finset.univ.image v, by simp [I]⟩
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG I hIfg).principal
  have hcoeff : ∀ i, f.coeff i ∈ I := by
    intro i
    by_cases hi : i ≤ m
    · exact Submodule.subset_span ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact I.zero_mem
  have hdiv : ∀ i, ∃ w : R, w * d = f.coeff i := by
    intro i
    have := hcoeff i
    rw [hd, Submodule.mem_span_singleton] at this
    exact this
  choose w hw using hdiv
  let u : ℕ → R := fun i => if m < i then 0 else w i
  have hu : ∀ i, u i * d = f.coeff i := by
    intro i
    by_cases hi : m < i
    · simp [u, hi, coeff_eq_zero_of_natDegree_lt hi]
    · simp [u, hi, hw]
  have hdI : d ∈ I := hd ▸ Submodule.mem_span_singleton_self d
  obtain ⟨r', hr'⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hdI
  let r : ℕ → R := fun i => if h : i < m + 1 then r' ⟨i, h⟩ else 0
  have hed : (∑ i ∈ Finset.range (m + 1), r i * u i) * d = d := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ Finset.range (m + 1), r i * u i * d
        = ∑ i : Fin (m + 1), r i * u i * d := (Fin.sum_univ_eq_sum_range (fun i => r i * u i * d) _).symm
      _ = ∑ i, r' i • v i := Finset.sum_congr rfl fun i _ => by
          simp only [r, i.isLt, ↓reduceDIte, mul_assoc, hu, smul_eq_mul, v]
      _ = d := hr'
  have key := content_one hsc (n := g.natDegree) (m := m) u (fun j => d * g.coeff j) r
    (fun i hi => by simp [u, hi])
    (fun j hj => by simp [coeff_eq_zero_of_natDegree_lt hj])
    (fun k => by
      rw [← mul_zero (1 : R), ← coeff_zero k, ← hfg, coeff_mul, one_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, hu])
    (fun j => by rw [← mul_assoc, hed])
  intro i j
  rw [← hu i, mul_assoc, key j, mul_zero]

/-- **McCoy fixed-point lemma.**  Let `R` be left McCoy, `e` an idempotent, `a ∈ eR(1-e)`,
`b ∈ (1-e)Re` and `p ∈ Re` with `p (a b) = p`.  Then `p = 0`.  Witness pair:
`F = p t - p a`, `G = (1 - b a) + (a + b) t + b a t²`, `F G = 0`, and `G` has no nonzero left
annihilator constant. -/
theorem eq_zero_of_mccoy
    (hmc : ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ C r * g = 0)
    {e a b p : R} (hea : e * a = a) (hae : a * e = 0) (heb : e * b = 0)
    (hpe : p * e = p) (hp : p * (a * b) = p) : p = 0 := by
  by_contra hp0
  have hpb : p * b = 0 := by rw [← hpe, mul_assoc, heb, mul_zero]
  have haa : a * a = 0 := by
    calc a * a = a * (e * a) := by rw [hea]
      _ = 0 := by rw [← mul_assoc, hae, zero_mul]
  have hpba : p * (b * a) = 0 := by rw [← mul_assoc, hpb, zero_mul]
  have hpaa : p * a * a = 0 := by rw [mul_assoc, haa, mul_zero]
  have hpab : p * a * b = p := by rw [mul_assoc, hp]
  have hpaba : p * a * (b * a) = p * a := by rw [← mul_assoc, hpab]
  set F : R[X] := C p * X - C (p * a) with hF
  set G : R[X] := C (1 - b * a) + C (a + b) * X + C (b * a) * X ^ 2 with hG
  have hGc : ∀ n, G.coeff n = (if n = 0 then 1 - b * a else 0) + (if n = 1 then a + b else 0) +
        (if n = 2 then b * a else 0) := fun n => by
      rw [hG, coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  have hFG : F * G = 0 := by
    ext k
    rw [hF, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_zero]
    rcases k with _ | k
    · simp only [hGc]
      simp [mul_sub, hpaba]
    · rw [coeff_X_mul, hGc, hGc]
      rcases k with _ | _ | _ | k
      · simp [mul_sub, mul_add, hpba, hpaa, hpab]
      · simp [mul_add, hpb, hpaba]
      · simp [hpba]
      · simp
  have hFne : F ≠ 0 := by
    intro h
    have := congrArg (fun f : R[X] => f.coeff 1) h
    exact hp0 (by simpa [hF, coeff_C] using this)
  have he0 : e ≠ 0 := by
    rintro rfl; exact hp0 (by rw [← hpe, mul_zero])
  have hGne : G ≠ 0 := by
    intro h
    have := congrArg (fun f : R[X] => e * f.coeff 0) h
    simp only [hGc] at this
    exact he0 (by simpa [mul_sub, ← mul_assoc, heb] using this)
  obtain ⟨r, hr0, hrG⟩ := hmc F G hFne hGne hFG
  have h0 := congrArg (fun f : R[X] => f.coeff 0) hrG
  have h2 := congrArg (fun f : R[X] => f.coeff 2) hrG
  simp only [coeff_C_mul, hGc] at h0 h2
  have h0' : r * (1 - b * a) = 0 := by simpa using h0
  have h2' : r * (b * a) = 0 := by simpa using h2
  rw [mul_sub, mul_one, h2', sub_zero] at h0'
  exact hr0 h0'

/-- **Corner vanishing.**  In a left Bezout, left McCoy, left co-Hopfian ring, `e R (1 - e) = 0`
for every idempotent `e`.  If `m = e x (1 - e) ≠ 0`, write `R e + R m = R d`, `β = d e`, `δ = d (1 - e)`,
`s β = e`, `s' δ = m`, `δ = ρ m`, `g = β s`, `a = s' (1 - g)`, `b = (1 - g) ρ`.  Then
`z = 1 - a b` kills `m` on the left (`z m = 0`), so it is not a unit, but has zero left annihilator
by `eq_zero_of_mccoy` at the idempotent `g`. -/
theorem corner_eq_zero [IsBezout R]
    (hmc : ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ C r * g = 0)
    (hch : ∀ x : R, (∀ y : R, y * x = 0 → y = 0) → IsUnit x)
    {e : R} (he : IsIdempotentElem e) (x : R) : e * x * (1 - e) = 0 := by
  classical
  by_contra hm0
  set m := e * x * (1 - e) with hm
  have hee : e * e = e := he.eq
  have hem : e * m = m := by rw [hm, ← mul_assoc, ← mul_assoc, hee]
  have hme : m * e = 0 := by rw [hm, mul_assoc, sub_mul, one_mul, hee, sub_self, mul_zero]
  have hm1 : m * (1 - e) = m := by rw [mul_sub, mul_one, hme, sub_zero]
  -- Bezout: `R e + R m = R d`
  let J : Ideal R := Submodule.span R {e, m}
  have hJ : J.FG := ⟨{e, m}, by simp [J]⟩
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG J hJ).principal
  have heJ : e ∈ J := Submodule.subset_span (by simp)
  have hmJ : m ∈ J := Submodule.subset_span (by simp)
  have hdJ : d ∈ J := hd ▸ Submodule.mem_span_singleton_self d
  rw [hd, Submodule.mem_span_singleton] at heJ hmJ
  obtain ⟨s0, hs0⟩ := heJ
  obtain ⟨s0', hs0'⟩ := hmJ
  obtain ⟨x1, x2, hx⟩ := Submodule.mem_span_pair.mp hdJ
  simp only [smul_eq_mul] at hs0 hs0' hx
  set β := d * e with hβ
  set ρ := x2 * e with hρ
  set s := e * s0 with hs
  set s' := e * s0' with hs'
  have hβe : β * e = β := by rw [hβ, mul_assoc, hee]
  have hδ : d * (1 - e) = ρ * m := by
    rw [← hx, add_mul, mul_assoc, mul_sub, mul_one, hee, sub_self, mul_zero, zero_add,
      mul_assoc, hm1, hρ, mul_assoc, hem]
  have hsβ : s * β = e := by rw [hs, hβ, mul_assoc, ← mul_assoc s0, hs0, hee, hee]
  have hsδ : s * (ρ * m) = 0 := by
    rw [← hδ, hs, mul_assoc, ← mul_assoc s0, hs0, ← mul_assoc, hee, mul_sub, mul_one, hee, sub_self]
  have hs'β : s' * β = 0 := by rw [hs', hβ, mul_assoc, ← mul_assoc s0', hs0', ← mul_assoc, hem, hme]
  have hs'δ : s' * (ρ * m) = m := by
    rw [← hδ, hs', mul_assoc, ← mul_assoc s0', hs0', ← mul_assoc, hem, hm1]
  have hes : e * s = s := by rw [hs, ← mul_assoc, hee]
  have hes' : e * s' = s' := by rw [hs', ← mul_assoc, hee]
  set g := β * s with hg
  have hgg : g * g = g := by rw [hg, mul_assoc, ← mul_assoc s, hsβ, ← mul_assoc, hβe]
  have hsg : s * g = s := by rw [hg, ← mul_assoc, hsβ, hes]
  have hs1g : s * (1 - g) = 0 := by rw [mul_sub, mul_one, hsg, sub_self]
  have h1g : (1 - g) * (1 - g) = 1 - g := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hgg, sub_self, sub_zero]
  have hg1g : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hgg, sub_self]
  set a := s' * (1 - g) with ha
  set b := (1 - g) * ρ with hb
  have hea : e * a = a := by rw [ha, ← mul_assoc, hes']
  have hbe : b * e = b := by rw [hb, hρ, mul_assoc, mul_assoc, hee]
  have habm : a * b * m = m := by
    have : (1 - g) * (ρ * m) = ρ * m := by
      rw [sub_mul, one_mul, hg, mul_assoc β s, hsδ, mul_zero, sub_zero]
    calc a * b * m = s' * ((1 - g) * (1 - g) * (ρ * m)) := by rw [ha, hb]; simp only [mul_assoc]
      _ = m := by rw [h1g, this, hs'δ]
  -- `z = 1 - a b`
  have hzm : (1 - a * b) * m = 0 := by rw [sub_mul, one_mul, habm, sub_self]
  have hz : ∀ y : R, y * (1 - a * b) = 0 → y = 0 := by
    intro y hy
    have hyab : y * (a * b) = y := by rw [mul_sub, mul_one, sub_eq_zero] at hy; exact hy.symm
    have hye : y * e = y := by rw [← hyab, mul_assoc, mul_assoc, hbe]
    have hys : y * s = 0 := by
      refine eq_zero_of_mccoy hmc (e := g) (a := β * a) (b := b * s) ?_ ?_ ?_ ?_ ?_
      · rw [hg, mul_assoc, ← mul_assoc s, hsβ, ← mul_assoc, hβe]
      · calc β * a * g = β * (s' * ((1 - g) * g)) := by rw [ha]; simp only [mul_assoc]
          _ = 0 := by rw [hg1g, mul_zero, mul_zero]
      · rw [hg, hb, mul_assoc, ← mul_assoc s, ← mul_assoc s, hs1g, zero_mul, zero_mul, mul_zero]
      · rw [mul_assoc, hsg]
      · calc y * s * (β * a * (b * s)) = y * (s * β) * (a * b) * s := by simp only [mul_assoc]
          _ = y * s := by rw [hsβ, hye, hyab]
    calc y = y * e := hye.symm
      _ = y * s * β := by rw [mul_assoc, hsβ]
      _ = 0 := by rw [hys, zero_mul]
  obtain ⟨u, hu⟩ := hch _ hz
  apply hm0
  calc m = ↑u⁻¹ * (1 - a * b) * m := by rw [← hu, Units.inv_mul, one_mul]
    _ = 0 := by rw [mul_assoc, hzm, mul_zero]

/-- **Left Bezout ∧ left McCoy ∧ left co-Hopfian ⟹ Abelian.** -/
theorem abelian_of_bezout_mccoy_coHopfian [IsBezout R]
    (hmc : ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ C r * g = 0)
    (hch : ∀ x : R, (∀ y : R, y * x = 0 → y = 0) → IsUnit x) :
    ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e := by
  intro e he x
  have h1 := corner_eq_zero hmc hch he x
  have h2 := corner_eq_zero hmc hch he.one_sub x
  rw [sub_sub_cancel] at h2
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h2
  rw [h1, h2]

end BezoutCommutativityHelpers

end DartLean
