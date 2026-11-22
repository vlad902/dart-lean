module

public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

/-! # Samuel's criterion for a non-UFD power series ring

P. Samuel, *On unique factorization domains*, Illinois J. Math. **5** (1961) 1–17, Theorem 4.1:
*let `A` be a domain, `a, b, c ∈ A`, `b` prime, `b` and `c` relatively prime,
`a^(i-1) ∉ Ab + Ac`, `a^i ∈ Ab^k + Ac^j`, `ijk − ij − jk − ki ≥ 0`. Then `A⟦X⟧` is not a UFD.*

We prove it for a Noetherian `A` (Samuel's step (c) uses that `A⟦X⟧_{S'}` is a Zariski ring) in the
case `(i, j, k) = (2, 3, 7)` (`not_uniqueFactorizationMonoid_powerSeries_of_sq_eq`), which is what
DaRT's `RING_000132` needs.  The argument is split into:

* `not_uniqueFactorizationMonoid_powerSeries_of_seq` — the general part: given elements
  `b_n` with `b_0 = b^t` and `b·b_{n+1} − a'·b_n ∈ A c^(n+1)` (Samuel's step (b); here `a' = a^(i-1)`),
  `A⟦X⟧` is not a UFD.  Samuel's series is `v = cb − a'X`; the `b_n` are the coefficients of
  `v' = Σ b_n c^(−n−1) X^n`, so `u = v v' ∈ A⟦X⟧`.  Krull's intersection theorem in the
  localization of `A⟦X⟧` at the series with constant term in `c^ℕ` puts `u` in `v·A⟦X⟧_{S'}`
  (this replaces Samuel's appeal to completions).  Instead of Samuel's step (a) we look at a prime
  factor `p` of `v` in `A⟦X⟧` with `b ∣ p(0)`: `p ∣ u`, which forces `c ∣ (v/p)(0)`, and then the
  `X`-coefficient of `v = p·(v/p)` puts `a'` in `Ab + Ac`.
* `exists_seq_of_sq_eq` — Samuel's step (b) for `(i, j, k) = (2, 3, 7)`, with explicit `b_n`:
  the truncation of `b^(7−n) a^n = b^(7-n) a^(n mod 2) (αb⁷ + γc³)^⌊n/2⌋` to the terms `c^(3r)`
  with `3r ≤ n`; the inequality `ijk − ij − jk − ki = 1 ≥ 0` is what keeps the `b`-exponents
  nonnegative.
-/

namespace DartLean.SamuelPowerSeries

open PowerSeries

variable {A : Type*} [CommRing A]

theorem dvd_of_dvd_mul_pow {b c : A} (hbc : ∀ d, c ∣ d * b → c ∣ d) :
    ∀ (n : ℕ) (d : A), c ∣ d * b ^ n → c ∣ d
  | 0, d, h => by simpa using h
  | n + 1, d, h => dvd_of_dvd_mul_pow hbc n d (hbc _ (by rwa [mul_assoc, ← pow_succ]))

/-- The series whose constant term is a power of `c`. -/
def S' (c : A) : Submonoid A⟦X⟧ where
  carrier := {f | ∃ n : ℕ, constantCoeff f = c ^ n}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [map_mul, hm, hn, pow_add]⟩

/-- **Krull step.** If `C (c^n) • u ∈ v A⟦X⟧ + X^n A⟦X⟧` for every `n`, then `s u ∈ v A⟦X⟧` for some
series `s` with constant term a power of `c`. -/
theorem exists_S'_mul_eq [IsNoetherianRing A] (c : A) (u v : A⟦X⟧)
    (h : ∀ n : ℕ, ∃ f g : A⟦X⟧, C (c ^ n) * u = v * f + X ^ n * g) :
    ∃ s ∈ S' c, ∃ w : A⟦X⟧, s * u = v * w := by
  let L := Localization (S' c)
  let φ := algebraMap A⟦X⟧ L
  let J : Ideal L := Ideal.span {φ v}
  let I : Ideal L := Ideal.span {φ X}
  have hI : I ≤ Ring.jacobson L := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ring.mem_jacobson_iff]
    intro y
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S' c) y
    obtain ⟨m, hm⟩ := s.property
    have hmem : X * g + (s : A⟦X⟧) ∈ S' c := ⟨m, by simp [hm]⟩
    have : (φ X * IsLocalization.mk' L g s + 1) * φ s = φ (X * g + (s : A⟦X⟧)) := by
      rw [add_mul, mul_assoc, IsLocalization.mk'_spec, map_add, map_mul, one_mul]
    exact isUnit_of_mul_isUnit_left (this ▸ IsLocalization.map_units L ⟨_, hmem⟩)
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := L ⧸ J) I hI
  have hu : Submodule.Quotient.mk (p := J) (φ u) = 0 := by
    rw [← Submodule.mem_bot L, ← hK, Submodule.mem_iInf]
    intro n
    obtain ⟨f, g, hfg⟩ := h n
    have hcn : IsUnit (φ (C (c ^ n))) := IsLocalization.map_units L (⟨C (c ^ n), n, by simp⟩ : S' c)
    obtain ⟨γ, hγ⟩ := hcn.exists_left_inv
    have : Submodule.Quotient.mk (p := J) (φ u) =
        (φ X) ^ n • Submodule.Quotient.mk (p := J) (γ * φ g) := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul]
      have e : φ u - φ X ^ n * (γ * φ g) = γ * φ f * φ v := by
        have := congrArg φ hfg
        rw [map_mul, map_add, map_mul, map_mul, map_pow φ X] at this
        linear_combination γ * this - φ u * hγ
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [this]
    have hX : φ X ^ n ∈ I ^ n := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n
    exact Submodule.smul_mem_smul (M := L ⧸ J) hX Submodule.mem_top
  rw [Submodule.Quotient.mk_eq_zero] at hu
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨⟨w, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S' c) z
  have e : φ (s * u) = φ (v * w) := by
    rw [map_mul, map_mul, ← hz]
    change φ s * (IsLocalization.mk' L w s * φ v) = φ v * φ w
    rw [← IsLocalization.mk'_spec L w s]; ring
  obtain ⟨s', hs'⟩ := (IsLocalization.eq_iff_exists (S' c) L).mp e
  exact ⟨s' * s, (S' c).mul_mem s'.property s.property, s' * w, by linear_combination hs'⟩

variable [IsDomain A]

/-- Coefficients of Samuel's `u = v v'`: `u(0) = b^(t+1)`, `u(n+1) = e n`. -/
def uc (b : A) (t : ℕ) (e : ℕ → A) : ℕ → A
  | 0 => b ^ (t + 1)
  | n + 1 => e n

omit [IsDomain A] in
/-- The truncations `Σ_{k ≤ N} b_k c^(N-k) X^k` of `c^(N+1) v'` witness
`c^n u ∈ v A⟦X⟧ + X^n A⟦X⟧`. -/
theorem truncation {a b c : A} (t : ℕ) (β e : ℕ → A) (h0 : β 0 = b ^ t)
    (he : ∀ n, b * β (n + 1) - a * β n = c ^ (n + 1) * e n) (n : ℕ) :
    ∃ f g : A⟦X⟧, C (c ^ n) * mk (uc b t e) = (C (c * b) - C a * X) * f + X ^ n * g := by
  cases n with
  | zero => exact ⟨0, mk (uc b t e), by simp⟩
  | succ N =>
    let f : A⟦X⟧ := mk fun k => if k ≤ N then β k * c ^ (N - k) else 0
    obtain ⟨g, hg⟩ : X ^ (N + 1) ∣ C (c ^ (N + 1)) * mk (uc b t e) - (C (c * b) - C a * X) * f := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [sub_mul, mul_assoc, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mk]
      cases m with
      | zero =>
        simp only [coeff_zero_X_mul, coeff_mk, uc, f, zero_le, ↓reduceIte, h0, mul_zero, sub_zero, Nat.sub_zero]
        ring
      | succ k =>
        obtain ⟨d, rfl⟩ : ∃ d, N = k + 1 + d := ⟨N - (k + 1), by omega⟩
        simp only [coeff_succ_X_mul, coeff_mk, uc, f, show k + 1 ≤ k + 1 + d by omega,
          show k ≤ k + 1 + d by omega, ↓reduceIte, show k + 1 + d - (k + 1) = d by omega,
          show k + 1 + d - k = d + 1 by omega]
        linear_combination (-(c ^ (d + 1))) * he k
    exact ⟨f, g, by linear_combination hg⟩

/-- **Samuel, Thm 4.1, general part.** `A` a Noetherian domain, `b` prime, `c` prime to `b`
(`c ∣ d b → c ∣ d`, `b ∤ c`), `a ∉ Ab + Ac`, and `b_n ∈ A` with `b_0 = b^t`,
`c^(n+1) ∣ b b_(n+1) − a b_n`.  Then `A⟦X⟧` is not a UFD.  (In Samuel's notation our `a` is
his `a^(i-1)`.) -/
theorem not_uniqueFactorizationMonoid_powerSeries_of_seq [IsNoetherianRing A] {a b c : A}
    (hb : Prime b) (hbc' : ¬ b ∣ c) (hbc : ∀ d, c ∣ d * b → c ∣ d)
    (ha : ∀ x y, a ≠ b * x + c * y) (t : ℕ) (β : ℕ → A) (h0 : β 0 = b ^ t)
    (hβ : ∀ n, c ^ (n + 1) ∣ b * β (n + 1) - a * β n) :
    ¬ UniqueFactorizationMonoid A⟦X⟧ := by
  intro hufm
  choose e he using hβ
  set u : A⟦X⟧ := mk (uc b t e) with hu
  set v : A⟦X⟧ := C (c * b) - C a * X with hv
  obtain ⟨s, ⟨m, hm⟩, w, hsw⟩ := exists_S'_mul_eq c u v (truncation t β e h0 he)
  have hc0 : c ≠ 0 := by rintro rfl; exact hbc' (dvd_zero b)
  have hv0' : constantCoeff v = c * b := by simp [hv]
  have hu0 : constantCoeff u = b ^ (t + 1) := by
    rw [hu, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, uc]
  have hv0 : v ≠ 0 := fun h => by
    rw [h, map_zero] at hv0'
    exact mul_ne_zero hc0 hb.ne_zero hv0'.symm
  -- a prime factor `p` of `v` with `b ∣ p(0)`
  have key : ∀ x : A⟦X⟧, x ≠ 0 → b ∣ constantCoeff x →
      ∃ p, Prime p ∧ p ∣ x ∧ b ∣ constantCoeff p := by
    intro x
    induction x using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd rfl h
    | h₂ x hx => intro _ hd; exact absurd (isUnit_of_dvd_unit hd (hx.map constantCoeff)) hb.not_isUnit
    | h₃ x p hx hp ih =>
      intro hne hd
      rw [map_mul] at hd
      rcases hb.dvd_or_dvd hd with h | h
      · exact ⟨p, hp, dvd_mul_right _ _, h⟩
      · obtain ⟨q, hq, hqx, hqb⟩ := ih (right_ne_zero_of_mul hne) h
        exact ⟨q, hq, hqx.mul_left _, hqb⟩
  obtain ⟨p, hp, ⟨r, hr⟩, ω, hω⟩ := key v hv0 (by rw [hv0']; exact dvd_mul_left _ _)
  have hpsu : p ∣ s * u := by rw [hsw, hr, mul_assoc]; exact dvd_mul_right _ _
  rcases hp.dvd_or_dvd hpsu with hps | ⟨q, hq⟩
  · have := map_dvd constantCoeff hps
    rw [hm, hω] at this
    exact hbc' (hb.dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) this))
  have hsq : (s : A⟦X⟧) * q = r * w := by
    apply mul_left_cancel₀ hp.ne_zero
    calc p * (s * q) = s * u := by rw [hq]; ring
      _ = v * w := hsw
      _ = p * (r * w) := by rw [hr]; ring
  have h1 := congrArg constantCoeff hsq
  have h2 := congrArg constantCoeff hsw
  have h3 := congrArg constantCoeff hr
  rw [map_mul, map_mul, hm] at h1
  rw [map_mul, map_mul, hm, hu0, hv0'] at h2
  rw [map_mul, hv0', hω] at h3
  -- `c ∣ r(0)`
  have hcr : c ∣ constantCoeff r := by
    cases m with
    | zero =>
      have : b ^ t = c * constantCoeff w := by
        apply mul_left_cancel₀ hb.ne_zero
        linear_combination h2
      have hcu : IsUnit c := isUnit_of_dvd_one
        (dvd_of_dvd_mul_pow hbc t 1 (by rw [one_mul, this]; exact dvd_mul_right _ _))
      obtain ⟨c', hc'⟩ := hcu.exists_left_inv
      exact absurd (by linear_combination (-a) * hc') (ha 0 (c' * a))
    | succ m =>
      have hw : constantCoeff w = c ^ m * b ^ t := by
        apply mul_left_cancel₀ (mul_ne_zero hc0 hb.ne_zero)
        linear_combination -h2
      rw [hw] at h1
      have : c * constantCoeff q = constantCoeff r * b ^ t := by
        apply mul_left_cancel₀ (pow_ne_zero m hc0)
        linear_combination h1
      exact dvd_of_dvd_mul_pow hbc t _ (this ▸ dvd_mul_right _ _)
  obtain ⟨ρ, hρ⟩ := hcr
  have h4 := congrArg (coeff 1) hr
  rw [coeff_mul, Finset.Nat.antidiagonal_succ] at h4
  simp only [hv, map_sub, coeff_C, Finset.Nat.antidiagonal_zero,
    Finset.map_singleton, Finset.sum_cons, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply,
    hω] at h4
  exact ha (-(ω * coeff 1 r)) (-(coeff 1 p * ρ)) (by simp at h4; linear_combination -h4 - coeff 1 p * hρ)

/-! ### Samuel's step (b) for `(i, j, k) = (2, 3, 7)` -/

section Seq237

variable (a b c α γ : A)

omit [IsDomain A] in
theorem pow_dvd_ite {N k : ℕ} {P : Prop} [Decidable P] (x : A) (h : P → N ≤ k) :
    c ^ N ∣ if P then x * c ^ k else 0 := by
  split_ifs with hP
  · exact Dvd.dvd.mul_left (pow_dvd_pow c (h hP)) _
  · exact dvd_zero _

/-- `C(m, r) α^(m-r) γ^r`, the coefficients of `(α B + γ Y)^m`. -/
def T (m r : ℕ) : A := (m.choose r : A) * α ^ (m - r) * γ ^ r

/-- `T m (r - 1)`, and `0` for `r = 0`. -/
def Tp (m : ℕ) : ℕ → A
  | 0 => 0
  | r + 1 => T α γ m r

omit [IsDomain A] in
theorem T_succ (m r : ℕ) : T α γ (m + 1) r = α * T α γ m r + γ * Tp α γ m r := by
  cases r with
  | zero => simp [T, Tp, pow_succ]; ring
  | succ r =>
    simp only [T, Tp, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    rcases Nat.lt_or_ge m (r + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; ring
    · obtain ⟨d, rfl⟩ : ∃ d, m = r + 1 + d := ⟨m - (r + 1), by omega⟩
      rw [show r + 1 + d - r = d + 1 by omega, show r + 1 + d - (r + 1) = d by omega]
      ring

omit [IsDomain A] in
theorem T_eq_zero {m r : ℕ} (h : m < r) : T α γ m r = 0 := by
  simp [T, Nat.choose_eq_zero_of_lt h]

/-- `b_(2m)`: the terms `c^(3r)`, `3r ≤ 2m`, of `b^(7-2m) (α b⁷ + γ c³)^m`. -/
def E (m : ℕ) : A := ∑ r ∈ Finset.range (m + 1),
  if 3 * r ≤ 2 * m then T α γ m r * b ^ (7 * (m - r) + 7 - 2 * m) * c ^ (3 * r) else 0

/-- `b_(2m+1)`: the terms `c^(3r)`, `3r ≤ 2m+1`, of `b^(6-2m) a (α b⁷ + γ c³)^m`. -/
def O (m : ℕ) : A := a * ∑ r ∈ Finset.range (m + 1),
  if 3 * r ≤ 2 * m + 1 then T α γ m r * b ^ (7 * (m - r) + 6 - 2 * m) * c ^ (3 * r) else 0

omit [IsDomain A] in
theorem odd_step (m : ℕ) : c ^ (2 * m + 1) ∣ b * O a b c α γ m - a * E b c α γ m := by
  have : b * O a b c α γ m - a * E b c α γ m = ∑ r ∈ Finset.range (m + 1), a *
      (b * (if 3 * r ≤ 2 * m + 1 then T α γ m r * b ^ (7 * (m - r) + 6 - 2 * m) * c ^ (3 * r)
        else 0) -
      (if 3 * r ≤ 2 * m then T α γ m r * b ^ (7 * (m - r) + 7 - 2 * m) * c ^ (3 * r) else 0)) := by
    simp only [O, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [this]
  refine Finset.dvd_sum fun r hr => Dvd.dvd.mul_left ?_ _
  rw [Finset.mem_range] at hr
  by_cases h1 : 3 * r ≤ 2 * m
  · rw [ite_eq_left (by omega), ite_eq_left h1,
      show 7 * (m - r) + 7 - 2 * m = 7 * (m - r) + 6 - 2 * m + 1 by omega]
    convert dvd_zero (c ^ (2 * m + 1)) using 2; ring
  · rw [ite_eq_right h1, sub_zero]
    refine Dvd.dvd.mul_left (pow_dvd_ite c _ fun h => by omega) _

omit [IsDomain A] in
theorem even_step (hrel : a ^ 2 = α * b ^ 7 + γ * c ^ 3) (m : ℕ) :
    c ^ (2 * m + 2) ∣ b * E b c α γ (m + 1) - a * O a b c α γ m := by
  -- the three pieces, all indexed by `r < m + 2`
  let e1 (r : ℕ) : A := if 3 * r ≤ 2 * (m + 1) then
    (α * T α γ m r + γ * Tp α γ m r) * b ^ (7 * (m + 1 - r) + 7 - 2 * (m + 1) + 1) * c ^ (3 * r)
    else 0
  let g (r : ℕ) : A := if 3 * r ≤ 2 * m + 1 then
    γ * T α γ m r * b ^ (7 * (m - r) + 6 - 2 * m) * c ^ (3 * r + 3) else 0
  let al (r : ℕ) : A := if 3 * r ≤ 2 * m + 1 then
    α * T α γ m r * b ^ (7 * (m - r) + 6 - 2 * m + 7) * c ^ (3 * r) else 0
  let g' : ℕ → A := fun r => match r with
    | 0 => 0
    | s + 1 => g s
  have hE : b * E b c α γ (m + 1) = ∑ r ∈ Finset.range (m + 2), e1 r := by
    simp only [E, Finset.mul_sum, e1]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [T_succ, pow_succ]; ring
    · simp
  have hO : a * O a b c α γ m = ∑ r ∈ Finset.range (m + 2), (al r + g' r) := by
    have hal : al (m + 1) = 0 := by simp [al, T_eq_zero α γ (Nat.lt_succ_self m)]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ al, Finset.sum_range_succ' g', hal, add_zero]
    simp only [g', add_zero]
    rw [← Finset.sum_add_distrib, O, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [al, g]
    split_ifs
    · rw [← mul_assoc, ← sq, hrel]; ring
    · simp
  rw [hE, hO, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun r hr => ?_
  rw [Finset.mem_range] at hr
  by_cases h1 : 3 * r ≤ 2 * m + 1
  · -- exact cancellation
    have hle : r ≤ m := by omega
    cases r with
    | zero =>
      simp only [e1, al, g', Tp, ite_eq_left (show 3 * 0 ≤ 2 * (m + 1) by omega), ite_eq_left h1]
      rw [show 7 * (m + 1 - 0) + 7 - 2 * (m + 1) + 1 = 7 * (m - 0) + 6 - 2 * m + 7 by omega]
      convert dvd_zero (c ^ (2 * m + 2)) using 2; ring
    | succ s =>
      simp only [e1, al, g', g, Tp, ite_eq_left (show 3 * (s + 1) ≤ 2 * (m + 1) by omega), ite_eq_left h1,
        ite_eq_left (show 3 * s ≤ 2 * m + 1 by omega)]
      rw [show 7 * (m + 1 - (s + 1)) + 7 - 2 * (m + 1) + 1 = 7 * (m - s) + 6 - 2 * m by omega,
        show 7 * (m - (s + 1)) + 6 - 2 * m + 7 = 7 * (m - s) + 6 - 2 * m by omega,
        show 3 * s + 3 = 3 * (s + 1) by ring]
      convert dvd_zero (c ^ (2 * m + 2)) using 2; ring
  · refine dvd_sub (pow_dvd_ite c _ fun _ => by omega) ?_
    refine dvd_add (by simp only [al, ite_eq_right h1]; exact dvd_zero _) ?_
    cases r with
    | zero => exact dvd_zero _
    | succ s => exact pow_dvd_ite c _ fun _ => by omega

omit [IsDomain A] in
/-- **Samuel, step (b), `(i, j, k) = (2, 3, 7)`.** If `a² = α b⁷ + γ c³`, there are `b_n` with
`b_0 = b⁷` and `c^(n+1) ∣ b b_(n+1) − a b_n`. -/
theorem exists_seq_of_sq_eq (hrel : a ^ 2 = α * b ^ 7 + γ * c ^ 3) :
    ∃ β : ℕ → A, β 0 = b ^ 7 ∧ ∀ n, c ^ (n + 1) ∣ b * β (n + 1) - a * β n := by
  refine ⟨fun n => if n % 2 = 0 then E b c α γ (n / 2) else O a b c α γ (n / 2), ?_, ?_⟩
  · simp [E, T]
  · intro n
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp only [show (2 * m + 1) % 2 = 1 by omega, show (2 * m) % 2 = 0 by omega,
        show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega, ↓reduceIte,
        one_ne_zero]
      exact odd_step a b c α γ m
    · simp only [show (2 * m + 1 + 1) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega, ↓reduceIte,
        one_ne_zero, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      exact even_step a b c α γ hrel m

end Seq237

/-- **Samuel, Thm 4.1, for `(i, j, k) = (2, 3, 7)`.** Let `A` be a Noetherian domain and
`a, b, c ∈ A` with `b` prime, `b ∤ c`, `c ∣ d b → c ∣ d`, `a ∉ Ab + Ac` and `a² ∈ Ab⁷ + Ac³`
(`2·3·7 − 2·3 − 3·7 − 7·2 = 1 ≥ 0`).  Then `A⟦X⟧` is not a UFD. -/
theorem not_uniqueFactorizationMonoid_powerSeries_of_sq_eq [IsNoetherianRing A] {a b c : A}
    (hb : Prime b) (hbc' : ¬ b ∣ c) (hbc : ∀ d, c ∣ d * b → c ∣ d)
    (ha : ∀ x y, a ≠ b * x + c * y) {α γ : A} (hrel : a ^ 2 = α * b ^ 7 + γ * c ^ 3) :
    ¬ UniqueFactorizationMonoid A⟦X⟧ :=
  let ⟨β, h0, hβ⟩ := exists_seq_of_sq_eq a b c α γ hrel
  not_uniqueFactorizationMonoid_powerSeries_of_seq hb hbc' hbc ha 7 β h0 hβ

end DartLean.SamuelPowerSeries
