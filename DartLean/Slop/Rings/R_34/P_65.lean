module

public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.Divisibility.DedekindHasse
public import DartLean.Slop.Rings.R_34.P_113
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

namespace DartLean

/-! # `RING_000034` (`ℤ[(1+√−19)/2]`) is a principal ideal domain (`PROP_000065`)

DART's reason: *"Has a Dedekind–Hasse norm that allows you to prove this."*  This file carries
that argument out for the field norm `N(p + qα) = p² + pq + 5q²`, `α = (1+√−19)/2`.

## The reduction

Given `a` and `b ≠ 0`, put `W = a·b̄` and `C = N(b) > 0`, so that `a/b = W/C`; then
`N(s·a − t·b)·C = N(s·W − t·C)` and `b ∣ a ↔ C ∣ W`.  Writing `2W = A₀ + B₀√−19` and `C₀ = 2C`
and dividing out `g = gcd(A₀, B₀, C₀)` gives `A`, `B`, `c` with `gcd(A, B, c) = 1` and
`c·W = C·V` for `V = A + B√−19 = (A−B) + 2Bα`; the target becomes

  `0 < N(s·V − t·c) < c²`   for some `s, t ∈ R`, whenever `c ∤ V`.

## The case analysis

* `c = 1` is excluded by `c ∤ V`, and `c = 2` forces `A`, `B` of opposite parity (both odd would
  give `2 ∣ V`, both even would contradict `gcd(A,B,2) = 1`); then `s = 1` and a suitable `t`
  leave remainder `1`.
* `c = 3`: `A² + 19B² ≢ 0 (mod 3)` because `−19 ≡ −1` is not a square mod `3`; take `s = V̄`.
* `c = 4`: if `A`, `B` are both odd then `A² + 19B² ≡ 4 (mod 8)` and `s = V̄/2 ∈ R` leaves
  remainder `2`; otherwise `4 ∤ A² + 19B²` and `s = V̄` works.
* `c = 5`: `s = 1`.  Choosing `Q = 2B − 5t₂ ∈ [−2,2]` and `E = 2P + Q ∈ [−5,5]`, the identity
  `4N = E² + 19Q²` and the parity `E ≡ Q (mod 2)` give `4N ≤ 92 < 100`.
* `c ≥ 6`: the classical Dedekind–Hasse step.  From `A X + B Y + c Z = 1`, the element
  `s = Y + X√−19` satisfies `s·V − t·c = r + √−19` for `t = q − Z√−19` and `A Y − 19 B X = cq + r`
  with `2|r| ≤ c`; then `N = r² + 19 ≤ c²/4 + 19 < c²`.
-/

/-! ### Coordinates -/

/-- `p + qα`. -/
noncomputable def mk34 (p q : ℤ) : R_34 := (p : R_34) + (q : R_34) * R_34_alpha

theorem mk34_p (p q : ℤ) : R_34_p (mk34 p q) = p := (R_34_coord_unique (x := mk34 p q) rfl).1
theorem mk34_q (p q : ℤ) : R_34_q (mk34 p q) = q := (R_34_coord_unique (x := mk34 p q) rfl).2

theorem mk34_eq_iff {p q p' q' : ℤ} : mk34 p q = mk34 p' q' ↔ p = p' ∧ q = q' := by
  constructor
  · intro h
    have h1 := congrArg R_34_p h
    have h2 := congrArg R_34_q h
    rw [mk34_p, mk34_p] at h1
    rw [mk34_q, mk34_q] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem mk34_zero : mk34 0 0 = 0 := by simp [mk34]

theorem mk34_eq_zero_iff {p q : ℤ} : mk34 p q = 0 ↔ p = 0 ∧ q = 0 := by
  rw [← mk34_zero, mk34_eq_iff]

theorem mk34_add (p q p' q' : ℤ) : mk34 p q + mk34 p' q' = mk34 (p + p') (q + q') := by
  simp only [mk34]; push_cast; ring

theorem mk34_sub (p q p' q' : ℤ) : mk34 p q - mk34 p' q' = mk34 (p - p') (q - q') := by
  simp only [mk34]; push_cast; ring

theorem mk34_mul (p q p' q' : ℤ) :
    mk34 p q * mk34 p' q' = mk34 (p * p' - 5 * (q * q')) (p * q' + q * p' + q * q') := by
  simp only [mk34]; push_cast
  linear_combination (((q : ℤ) : R_34) * ((q' : ℤ) : R_34)) * R_34_alpha_sq

theorem mk34_intCast (n : ℤ) : ((n : ℤ) : R_34) = mk34 n 0 := by simp [mk34]

theorem mk34_one : (1 : R_34) = mk34 1 0 := by
  have : ((1 : ℤ) : R_34) = mk34 1 0 := mk34_intCast 1
  simpa using this

theorem nrm_mk34 (p q : ℤ) : R_34_nrm (mk34 p q) = p ^ 2 + p * q + 5 * q ^ 2 := R_34_nrm_eq p q

theorem conj_mk34 (p q : ℤ) : R_34_conj (mk34 p q) = mk34 (p + q) (-q) := by
  simp only [mk34]
  rw [map_add, map_mul, map_intCast, map_intCast, R_34_conj_alpha]
  push_cast
  ring

theorem R_34_nrm_conj (x : R_34) : R_34_nrm (R_34_conj x) = R_34_nrm x := by
  obtain ⟨p, q, hx⟩ := R_34_gen x
  have hx' : x = mk34 p q := hx
  rw [hx', conj_mk34, nrm_mk34, nrm_mk34]
  ring

theorem R_34_nrm_eq_zero_iff {x : R_34} : R_34_nrm x = 0 ↔ x = 0 := by
  obtain ⟨p, q, hx⟩ := R_34_gen x
  have hx' : x = mk34 p q := hx
  rw [hx', nrm_mk34, mk34_eq_zero_iff]
  constructor
  · intro h
    have h4 : (2 * p + q) ^ 2 + 19 * q ^ 2 = 0 := by linear_combination 4 * h
    have hq2 : q ^ 2 = 0 := by nlinarith [sq_nonneg (2 * p + q), sq_nonneg q]
    have hq : q = 0 := sq_eq_zero_iff.mp hq2
    rw [hq] at h
    have hp2 : p ^ 2 = 0 := by linarith [h]
    exact ⟨sq_eq_zero_iff.mp hp2, hq⟩
  · rintro ⟨rfl, rfl⟩; ring

theorem intCast_dvd_mk34 {c p q : ℤ} : (c : R_34) ∣ mk34 p q ↔ c ∣ p ∧ c ∣ q := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨u₁, u₂, hu'⟩ := R_34_gen u
    have hu'' : u = mk34 u₁ u₂ := hu'
    rw [hu'', mk34_intCast, mk34_mul] at hu
    obtain ⟨h1, h2⟩ := mk34_eq_iff.mp hu
    exact ⟨⟨u₁, by linarith⟩, ⟨u₂, by linarith⟩⟩
  · rintro ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
    exact ⟨mk34 u₁ u₂, by rw [mk34_intCast, mk34_mul]; rw [mk34_eq_iff]; constructor <;> ring⟩

theorem R_34_nrm_pos {x : R_34} (h : x ≠ 0) : 0 < R_34_nrm x :=
  lt_of_le_of_ne (R_34_nrm_nonneg x) (fun hc => h (R_34_nrm_eq_zero_iff.mp hc.symm))

/-! ### The Dedekind–Hasse step, case by case -/

/-- `c ≥ 6`: the classical argument. -/
theorem R_34_core_big {A B c : ℤ} (hc : 6 ≤ c) (X Y Z : ℤ) (hbez : A * X + B * Y + c * Z = 1) :
    ∃ s t : R_34, 0 < R_34_nrm (s * mk34 (A - B) (2 * B) - t * (c : R_34)) ∧
      R_34_nrm (s * mk34 (A - B) (2 * B) - t * (c : R_34)) < c ^ 2 := by
  obtain ⟨q, r, hqr, hr1, hr2⟩ :
      ∃ q r : ℤ, Y * A - 19 * (X * B) = c * q + r ∧ -c ≤ 2 * r ∧ 2 * r ≤ c := by
    set PP := Y * A - 19 * (X * B) with hPP
    have hd := Int.mul_ediv_add_emod PP c
    have h0 := Int.emod_nonneg PP (by omega : c ≠ 0)
    have h1 := Int.emod_lt_of_pos PP (by omega : 0 < c)
    by_cases h : 2 * (PP % c) ≤ c
    · exact ⟨PP / c, PP % c, by linarith [hd], by linarith, h⟩
    · exact ⟨PP / c + 1, PP % c - c, by linear_combination -hd, by linarith, by linarith⟩
  have hsv : mk34 (Y - X) (2 * X) * mk34 (A - B) (2 * B)
      - mk34 (q + Z) (-2 * Z) * (c : R_34) = mk34 (r - 1) 2 := by
    rw [mk34_intCast, mk34_mul, mk34_mul, mk34_sub, mk34_eq_iff]
    constructor
    · linear_combination hqr - hbez
    · linear_combination 2 * hbez
  refine ⟨mk34 (Y - X) (2 * X), mk34 (q + Z) (-2 * Z), ?_, ?_⟩ <;> rw [hsv, nrm_mk34]
  · nlinarith [sq_nonneg (r - 1), sq_nonneg r]
  · have h4 : 4 * r ^ 2 ≤ c ^ 2 := by nlinarith
    have hcc : 36 ≤ c ^ 2 := by nlinarith
    nlinarith

/-- The "conjugate" step: usable whenever `c ∤ N(V) = A² + 19B²`. -/
theorem R_34_core_conj {A B c : ℤ} (hc : 0 < c) (hnd : ¬ (c ∣ (A ^ 2 + 19 * B ^ 2))) :
    ∃ s t : R_34, 0 < R_34_nrm (s * mk34 (A - B) (2 * B) - t * (c : R_34)) ∧
      R_34_nrm (s * mk34 (A - B) (2 * B) - t * (c : R_34)) < c ^ 2 := by
  obtain ⟨q, r, hqr, hr0, hrc⟩ :
      ∃ q r : ℤ, A ^ 2 + 19 * B ^ 2 = c * q + r ∧ 1 ≤ r ∧ r ≤ c - 1 := by
    set M := A ^ 2 + 19 * B ^ 2 with hM
    have hd := Int.mul_ediv_add_emod M c
    have h0 := Int.emod_nonneg M (by omega : c ≠ 0)
    have h1 := Int.emod_lt_of_pos M hc
    have hne : M % c ≠ 0 := fun hc' => hnd (Int.dvd_of_emod_eq_zero hc')
    exact ⟨M / c, M % c, by linarith [hd], by omega, by omega⟩
  have hsv : mk34 (A + B) (-2 * B) * mk34 (A - B) (2 * B) - mk34 q 0 * (c : R_34)
      = mk34 r 0 := by
    rw [mk34_intCast, mk34_mul, mk34_mul, mk34_sub, mk34_eq_iff]
    constructor
    · linear_combination hqr
    · ring
  refine ⟨mk34 (A + B) (-2 * B), mk34 q 0, ?_, ?_⟩ <;> rw [hsv, nrm_mk34]
  · nlinarith
  · nlinarith

/-- `c = 2`, with `A − B` odd. -/
theorem R_34_core_two {A B : ℤ} (hodd : ¬ ((2 : ℤ) ∣ (A - B))) :
    ∃ s t : R_34, 0 < R_34_nrm (s * mk34 (A - B) (2 * B) - t * ((2 : ℤ) : R_34)) ∧
      R_34_nrm (s * mk34 (A - B) (2 * B) - t * ((2 : ℤ) : R_34)) < (2 : ℤ) ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, A - B = 2 * k + 1 := ⟨(A - B - 1) / 2, by omega⟩
  have hsv : (1 : R_34) * mk34 (A - B) (2 * B) - mk34 k B * ((2 : ℤ) : R_34) = mk34 1 0 := by
    rw [one_mul, mk34_intCast, mk34_mul, mk34_sub, mk34_eq_iff]
    constructor
    · linear_combination hk
    · ring
  refine ⟨1, mk34 k B, ?_, ?_⟩ <;> rw [hsv, nrm_mk34] <;> norm_num

/-- `c = 4` with `A`, `B` both odd. -/
theorem R_34_core_four_odd {A B k l : ℤ} (hA : A = 2 * k + 1) (hB : B = 2 * l + 1) :
    ∃ s t : R_34, 0 < R_34_nrm (s * mk34 (A - B) (2 * B) - t * ((4 : ℤ) : R_34)) ∧
      R_34_nrm (s * mk34 (A - B) (2 * B) - t * ((4 : ℤ) : R_34)) < (4 : ℤ) ^ 2 := by
  subst hA
  subst hB
  obtain ⟨k', hk'⟩ : ∃ k' : ℤ, k ^ 2 + k = 2 * k' := by
    obtain ⟨w, hw⟩ := Int.even_mul_succ_self k
    exact ⟨w, by linear_combination hw⟩
  obtain ⟨l', hl'⟩ : ∃ l' : ℤ, l ^ 2 + l = 2 * l' := by
    obtain ⟨w, hw⟩ := Int.even_mul_succ_self l
    exact ⟨w, by linear_combination hw⟩
  have hsv : mk34 (k + l + 1) (-(2 * l + 1)) * mk34 ((2 * k + 1) - (2 * l + 1))
      (2 * (2 * l + 1)) - mk34 (k' + 19 * l' + 2) 0 * ((4 : ℤ) : R_34) = mk34 2 0 := by
    rw [mk34_intCast, mk34_mul, mk34_mul, mk34_sub, mk34_eq_iff]
    constructor
    · linear_combination 2 * hk' + 38 * hl'
    · ring
  refine ⟨mk34 (k + l + 1) (-(2 * l + 1)), mk34 (k' + 19 * l' + 2) 0, ?_, ?_⟩ <;>
    rw [hsv, nrm_mk34] <;> norm_num

/-- `c = 5`. -/
theorem R_34_core_five {A B : ℤ} (h : ¬ ((5 : ℤ) ∣ A ∧ (5 : ℤ) ∣ B)) :
    ∃ s t : R_34, 0 < R_34_nrm (s * mk34 (A - B) (2 * B) - t * ((5 : ℤ) : R_34)) ∧
      R_34_nrm (s * mk34 (A - B) (2 * B) - t * ((5 : ℤ) : R_34)) < (5 : ℤ) ^ 2 := by
  obtain ⟨t₂, Q, hQ, hQ1, hQ2⟩ :
      ∃ t₂ Q : ℤ, Q = 2 * B - 5 * t₂ ∧ -2 ≤ Q ∧ Q ≤ 2 :=
    ⟨(2 * B + 2) / 5, 2 * B - 5 * ((2 * B + 2) / 5), rfl, by omega, by omega⟩
  obtain ⟨t₁, E, hE, hE1, hE2⟩ :
      ∃ t₁ E : ℤ, E = 2 * (A - B - 5 * t₁) + Q ∧ -5 ≤ E ∧ E ≤ 5 :=
    ⟨(2 * (A - B) + Q + 5) / 10,
      2 * (A - B - 5 * ((2 * (A - B) + Q + 5) / 10)) + Q, rfl, by omega, by omega⟩
  have hsv : (1 : R_34) * mk34 (A - B) (2 * B) - mk34 t₁ t₂ * ((5 : ℤ) : R_34)
      = mk34 (A - B - 5 * t₁) Q := by
    rw [one_mul, mk34_intCast, mk34_mul, mk34_sub, mk34_eq_iff]
    constructor
    · ring
    · linear_combination -hQ
  have hne : mk34 (A - B - 5 * t₁) Q ≠ 0 := by
    rw [Ne, mk34_eq_zero_iff]
    rintro ⟨hp, hq⟩
    exact h ⟨⟨B - 2 * t₂ + t₁, by omega⟩, ⟨B - 2 * t₂, by omega⟩⟩
  refine ⟨1, mk34 t₁ t₂, ?_, ?_⟩ <;> rw [hsv]
  · exact R_34_nrm_pos hne
  · rw [nrm_mk34]
    have hkey : E * E + 19 * (Q * Q) < 100 := by
      interval_cases Q <;> interval_cases E <;> omega
    nlinarith [hE]

/-- **The Dedekind–Hasse step for `ℤ[(1+√−19)/2]`**, in reduced coordinates. -/
theorem R_34_core {A B c : ℤ} (hc : 0 < c) (X Y Z : ℤ) (hbez : A * X + B * Y + c * Z = 1)
    (hnd : ¬ ((c : R_34) ∣ mk34 (A - B) (2 * B))) :
    ∃ s t : R_34, 0 < R_34_nrm (s * mk34 (A - B) (2 * B) - t * (c : R_34)) ∧
      R_34_nrm (s * mk34 (A - B) (2 * B) - t * (c : R_34)) < c ^ 2 := by
  have hg : ∀ d : ℤ, d ∣ A → d ∣ B → d ∣ c → d ∣ 1 := by
    intro d h1 h2 h3
    rw [← hbez]
    exact dvd_add (dvd_add (h1.mul_right X) (h2.mul_right Y)) (h3.mul_right Z)
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hnd (by simp)
  rcases lt_or_ge c 6 with hlt | hge
  · have hc2 : 2 ≤ c := by omega
    interval_cases c
    · -- `c = 2`
      refine R_34_core_two ?_
      intro hdvd
      exact hnd (intCast_dvd_mk34.mpr ⟨hdvd, ⟨B, by ring⟩⟩)
    · -- `c = 3`
      refine R_34_core_conj (by norm_num) ?_
      intro hdvd
      have hAB : ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B) := by
        rintro ⟨h1, h2⟩
        have h3 := hg 3 h1 h2 dvd_rfl
        norm_num at h3
      refine hAB ?_
      have hz : ((A : ZMod 3)) ^ 2 + 19 * ((B : ZMod 3)) ^ 2 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (A ^ 2 + 19 * B ^ 2) 3).mpr (by
          exact_mod_cast hdvd)
        push_cast at h
        exact h
      have key : ∀ u v : ZMod 3, u ^ 2 + 19 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
      obtain ⟨h1, h2⟩ := key _ _ hz
      exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd A 3).mp h1,
        by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd B 3).mp h2⟩
    · -- `c = 4`
      have hAB : ¬ ((2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B) := by
        rintro ⟨h1, h2⟩
        have h3 := hg 2 h1 h2 (by norm_num)
        norm_num at h3
      have hmod4 : ∀ T w : ℤ, 4 * T + 3 ≠ 4 * w := by intro T w; omega
      have hmod4' : ∀ T w : ℤ, 4 * T + 1 ≠ 4 * w := by intro T w; omega
      obtain ⟨ka, hka⟩ : ∃ k : ℤ, A = 2 * k ∨ A = 2 * k + 1 := ⟨A / 2, by omega⟩
      obtain ⟨lb, hlb⟩ : ∃ l : ℤ, B = 2 * l ∨ B = 2 * l + 1 := ⟨B / 2, by omega⟩
      rcases hka with hka | hka <;> rcases hlb with hlb | hlb
      · exact absurd ⟨⟨ka, hka⟩, ⟨lb, hlb⟩⟩ hAB
      · refine R_34_core_conj (by norm_num) ?_
        rintro ⟨w, hw⟩
        refine hmod4 (ka ^ 2 + 19 * lb ^ 2 + 19 * lb + 4) w ?_
        rw [← hw, hka, hlb]; ring
      · refine R_34_core_conj (by norm_num) ?_
        rintro ⟨w, hw⟩
        refine hmod4' (ka ^ 2 + ka + 19 * lb ^ 2) w ?_
        rw [← hw, hka, hlb]; ring
      · exact R_34_core_four_odd hka hlb
    · -- `c = 5`
      refine R_34_core_five ?_
      rintro ⟨h1, h2⟩
      have h3 := hg 5 h1 h2 dvd_rfl
      norm_num at h3
  · exact R_34_core_big hge X Y Z hbez

/-! ### Bézout for three integers with no common factor -/

theorem exists_bezout3 {A B c : ℤ} (hg : ∀ d : ℤ, d ∣ A → d ∣ B → d ∣ c → d ∣ 1) :
    ∃ X Y Z : ℤ, A * X + B * Y + c * Z = 1 := by
  set G1 : ℤ := ((Int.gcd A B : ℕ) : ℤ) with hG1
  have hG1A : G1 ∣ A := Int.gcd_dvd_left A B
  have hG1B : G1 ∣ B := Int.gcd_dvd_right A B
  have hcop : ((Int.gcd G1 c : ℕ) : ℤ) = 1 := by
    refine Int.eq_one_of_dvd_one (by positivity) ?_
    exact hg _ ((Int.gcd_dvd_left G1 c).trans hG1A) ((Int.gcd_dvd_left G1 c).trans hG1B)
      (Int.gcd_dvd_right G1 c)
  have h1 : (1 : ℤ) = G1 * Int.gcdA G1 c + c * Int.gcdB G1 c := by
    rw [← hcop]
    exact Int.gcd_eq_gcd_ab G1 c
  have h2 : G1 = A * Int.gcdA A B + B * Int.gcdB A B := Int.gcd_eq_gcd_ab A B
  exact ⟨Int.gcdA A B * Int.gcdA G1 c, Int.gcdB A B * Int.gcdA G1 c, Int.gcdB G1 c, by
    rw [h1, h2]; ring⟩

/-! ### The Dedekind–Hasse property, and the theorem -/

/-- **`N(p + qα) = p² + pq + 5q²` is a Dedekind–Hasse norm on `ℤ[(1+√−19)/2]`.** -/
theorem R_34_dedekindHasse (a b : R_34) (hb : b ≠ 0) :
    b ∣ a ∨ ∃ s t : R_34, 0 < R_34_nrm (s * a - t * b) ∧
      R_34_nrm (s * a - t * b) < R_34_nrm b := by
  classical
  set C : ℤ := R_34_nrm b with hCdef
  have hCpos : 0 < C := R_34_nrm_pos hb
  set W : R_34 := a * R_34_conj b with hWdef
  have hCW : ((C : ℤ) : R_34) = b * R_34_conj b := R_34_nrm_cast b
  have hCne : ((C : ℤ) : R_34) ≠ 0 := by
    intro h
    have : C = 0 := R_34_intCast_injective (by simpa using h)
    omega
  have hcb : R_34_conj b ≠ 0 := by
    intro h0
    have h := R_34_nrm_conj b
    rw [h0, R_34_nrm_eq_zero_iff.mpr rfl] at h
    omega
  -- coordinates of `W`
  obtain ⟨x, y, hW⟩ := R_34_gen W
  have hWmk : W = mk34 x y := hW
  set G : ℤ := ((Int.gcd (Int.gcd (2 * x + y) y) (2 * C) : ℕ) : ℤ) with hGdef
  have hGA : G ∣ 2 * x + y := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  have hGB : G ∣ y := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
  have hGC : G ∣ 2 * C := Int.gcd_dvd_right _ _
  have hGpos : 0 < G := by
    have hne : Int.gcd ((Int.gcd (2 * x + y) y : ℕ) : ℤ) (2 * C) ≠ 0 := by
      intro h
      have h2 := (Int.gcd_eq_zero_iff.mp h).2
      omega
    have hp : 0 < Int.gcd ((Int.gcd (2 * x + y) y : ℕ) : ℤ) (2 * C) := Nat.pos_of_ne_zero hne
    rw [hGdef]
    exact_mod_cast hp
  obtain ⟨A, hA⟩ := hGA
  obtain ⟨B, hB⟩ := hGB
  obtain ⟨c, hcc⟩ := hGC
  have hc : 0 < c := by nlinarith
  set V : R_34 := mk34 (A - B) (2 * B) with hVdef
  -- `c·W = C·V`
  have hV : ((c : ℤ) : R_34) * W = ((C : ℤ) : R_34) * V := by
    have h2W : ((2 : ℤ) : R_34) * W = ((G : ℤ) : R_34) * V := by
      rw [hWmk, hVdef, mk34_intCast, mk34_intCast, mk34_mul, mk34_mul, mk34_eq_iff]
      constructor
      · linear_combination hA - hB
      · linear_combination 2 * hB
    have h2ne : ((2 : ℤ) : R_34) ≠ 0 := by
      intro h
      have : (2 : ℤ) = 0 := R_34_intCast_injective (by simpa using h)
      omega
    refine mul_left_cancel₀ h2ne ?_
    calc ((2 : ℤ) : R_34) * (((c : ℤ) : R_34) * W)
        = ((c : ℤ) : R_34) * (((2 : ℤ) : R_34) * W) := by ring
      _ = ((c : ℤ) : R_34) * (((G : ℤ) : R_34) * V) := by rw [h2W]
      _ = (((c * G : ℤ)) : R_34) * V := by push_cast; ring
      _ = (((2 * C : ℤ)) : R_34) * V := by rw [show c * G = 2 * C by linarith]
      _ = ((2 : ℤ) : R_34) * (((C : ℤ) : R_34) * V) := by push_cast; ring
  have hcne : ((c : ℤ) : R_34) ≠ 0 := by
    intro h
    have : c = 0 := R_34_intCast_injective (by simpa using h)
    omega
  -- the two divisibility translations
  have hdvd1 : b ∣ a ↔ ((C : ℤ) : R_34) ∣ W := by
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, by rw [hWdef, hCW]; ring⟩
    · rintro ⟨v, hv⟩
      rw [hWdef, hCW] at hv
      have hz : R_34_conj b * (a - b * v) = 0 := by linear_combination hv
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd h hcb
      · exact ⟨v, by linear_combination h⟩
  have hdvd2 : ((C : ℤ) : R_34) ∣ W ↔ ((c : ℤ) : R_34) ∣ V := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, mul_left_cancel₀ hCne ?_⟩
      rw [← hV, hu]; ring
    · rintro ⟨u, hu⟩
      refine ⟨u, mul_left_cancel₀ hcne ?_⟩
      rw [hV, hu]; ring
  -- the two norm translations
  have hn1 : ∀ s t : R_34,
      R_34_nrm (s * a - t * b) * C = R_34_nrm (s * W - t * ((C : ℤ) : R_34)) := by
    intro s t
    have h : (s * a - t * b) * R_34_conj b = s * W - t * ((C : ℤ) : R_34) := by
      rw [hWdef, hCW]; ring
    rw [← h, R_34_nrm_mul, R_34_nrm_conj]
  have hn2 : ∀ s t : R_34, c ^ 2 * R_34_nrm (s * W - t * ((C : ℤ) : R_34))
      = C ^ 2 * R_34_nrm (s * V - t * ((c : ℤ) : R_34)) := by
    intro s t
    have h : ((c : ℤ) : R_34) * (s * W - t * ((C : ℤ) : R_34))
        = ((C : ℤ) : R_34) * (s * V - t * ((c : ℤ) : R_34)) := by
      linear_combination s * hV
    have h' := congrArg R_34_nrm h
    rw [R_34_nrm_mul, R_34_nrm_mul, R_34_nrm_intCast, R_34_nrm_intCast] at h'
    exact h'
  by_cases hd : b ∣ a
  · exact Or.inl hd
  refine Or.inr ?_
  have hnd : ¬ (((c : ℤ)) : R_34) ∣ V := fun h => hd (hdvd1.mpr (hdvd2.mpr h))
  have hg : ∀ d : ℤ, d ∣ A → d ∣ B → d ∣ c → d ∣ 1 := by
    intro d h1 h2 h3
    have ha : G * d ∣ 2 * x + y := by rw [hA]; exact mul_dvd_mul_left G h1
    have hb : G * d ∣ y := by rw [hB]; exact mul_dvd_mul_left G h2
    have hcd : G * d ∣ 2 * C := by rw [hcc]; exact mul_dvd_mul_left G h3
    have hGd : G * d ∣ G := by
      rw [hGdef]
      exact Int.dvd_coe_gcd (Int.dvd_coe_gcd ha hb) hcd
    obtain ⟨w, hw⟩ := hGd
    refine ⟨w, ?_⟩
    have hh : G * (d * w) = G * 1 := by linear_combination -hw
    exact (mul_left_cancel₀ hGpos.ne' hh).symm
  obtain ⟨X, Y, Z, hbez⟩ := exists_bezout3 hg
  obtain ⟨s, t, h1, h2⟩ := R_34_core hc X Y Z hbez (by rw [← hVdef]; exact hnd)
  refine ⟨s, t, ?_, ?_⟩
  · have e2 := hn2 s t
    have e1 := hn1 s t
    have hc2 : 0 < c ^ 2 := by positivity
    have hC2 : 0 < C ^ 2 := by positivity
    have hN1 : 0 < R_34_nrm (s * W - t * ((C : ℤ) : R_34)) := by nlinarith
    nlinarith
  · have e2 := hn2 s t
    have e1 := hn1 s t
    have hc2 : 0 < c ^ 2 := by positivity
    have hN1 : R_34_nrm (s * W - t * ((C : ℤ) : R_34)) < C ^ 2 := by nlinarith
    nlinarith

/-- **`ℤ[(1+√−19)/2]` is a principal ideal domain.** -/
instance R_34_isPrincipalIdealRing : IsPrincipalIdealRing R_34 :=
  isPrincipalIdealRing_of_dedekindHasse R_34_nrm R_34_nrm_nonneg
    (fun _ => R_34_nrm_eq_zero_iff) R_34_dedekindHasse

/-- DART records `PROP_000065` (principal ideal domain) as **true** for `RING_000034`. -/
@[dart_ring_property]
theorem P_65_left_R_34 : P_65.left R_34 := ⟨inferInstance, R_34_isPrincipalIdealRing⟩

end DartLean
