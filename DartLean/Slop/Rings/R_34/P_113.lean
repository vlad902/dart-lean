module

public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.Rings.R_34.P_111

@[expose] public section

namespace DartLean

/-! # `RING_000034` (`ℤ[(1+√-19)/2]`) is **not** a Euclidean domain (`PROP_000113`)

The textbook argument (Motzkin's criterion / "no universal side divisor"): if `R` is a Euclidean
domain which is not a field, pick `u` minimal — for the Euclidean valuation's well-founded
relation — among the nonzero non-units.  Division with remainder by `u` then shows

  for every `x` there is `z ∈ {0} ∪ Rˣ` with `u ∣ x − z`,

i.e. `u` is a *universal side divisor*.  For `R = ℤ[α]`, `α = (1+√−19)/2`, the units are just
`±1` (`R_34_isUnit_iff`, from the norm form `N(p + qα) = p² + pq + 5q²`, whose value `1` forces
`q = 0`), so applying the above to `x = 2` gives `N(u) ∣ N(2 − z) ∈ {4, 1, 9}` and applying it to
`x = α` gives `N(u) ∣ N(α − z) ∈ {5, 5, 7}`.  Each of the six pairs is coprime, so `N(u) = 1` and
`u` is a unit — a contradiction.

Together with `P_65` this is the classical example of a principal ideal domain that is not
Euclidean; DART records `PROP_000113` as **false** here. -/

/-! ### The integral coordinates and the norm -/

/-- The rational coordinate of `x = p + qα`. -/
noncomputable def R_34_p (x : R_34) : ℤ := (R_34_gen x).choose

/-- The `α`-coordinate of `x = p + qα`. -/
noncomputable def R_34_q (x : R_34) : ℤ := (R_34_gen x).choose_spec.choose

theorem R_34_coord_spec (x : R_34) :
    x = ((R_34_p x : ℤ) : R_34) + ((R_34_q x : ℤ) : R_34) * R_34_alpha :=
  (R_34_gen x).choose_spec.choose_spec

theorem R_34_coord_unique {x : R_34} {p q : ℤ}
    (h : x = (p : R_34) + (q : R_34) * R_34_alpha) : R_34_p x = p ∧ R_34_q x = q := by
  have hs := R_34_coord_spec x
  have h2 : ((R_34_p x - p : ℤ) : R_34) + ((R_34_q x - q : ℤ) : R_34) * R_34_alpha = 0 := by
    push_cast
    linear_combination h - hs
  obtain ⟨ha, hb⟩ := R_34_indep _ _ h2
  omega

/-- The field norm `N(p + qα) = p² + pq + 5q²` of `ℚ(√−19)`, restricted to `R_34`. -/
noncomputable def R_34_nrm (x : R_34) : ℤ :=
  (R_34_p x) ^ 2 + (R_34_p x) * (R_34_q x) + 5 * (R_34_q x) ^ 2

theorem R_34_nrm_eq (p q : ℤ) :
    R_34_nrm ((p : R_34) + (q : R_34) * R_34_alpha) = p ^ 2 + p * q + 5 * q ^ 2 := by
  obtain ⟨h1, h2⟩ := R_34_coord_unique (x := (p : R_34) + (q : R_34) * R_34_alpha) rfl
  rw [R_34_nrm, h1, h2]

theorem R_34_intCast_injective : Function.Injective (fun n : ℤ => (n : R_34)) := by
  intro a b hab
  refine R_34_algebraMap_injective ?_
  simpa [algebraMap_int_eq, eq_intCast] using hab

/-- `N(x) = x · x̄`. -/
theorem R_34_nrm_cast (x : R_34) : ((R_34_nrm x : ℤ) : R_34) = x * R_34_conj x := by
  obtain ⟨p, q, hx⟩ := R_34_gen x
  obtain ⟨hp, hq⟩ := R_34_coord_unique hx
  have hc : R_34_conj x
      = ((p : ℤ) : R_34) + ((q : ℤ) : R_34) * (((1 : ℤ) : R_34) - R_34_alpha) := by
    conv_lhs => rw [hx]
    simp [map_add, map_mul, R_34_conj_alpha]
  rw [R_34_nrm, hp, hq, hc, hx]
  push_cast
  linear_combination (((q : ℤ) : R_34) ^ 2) * R_34_alpha_sq

theorem R_34_nrm_mul (x y : R_34) : R_34_nrm (x * y) = R_34_nrm x * R_34_nrm y := by
  refine R_34_intCast_injective ?_
  change ((R_34_nrm (x * y) : ℤ) : R_34) = ((R_34_nrm x * R_34_nrm y : ℤ) : R_34)
  push_cast
  rw [R_34_nrm_cast, R_34_nrm_cast, R_34_nrm_cast, map_mul]
  ring

theorem R_34_nrm_dvd {x y : R_34} (h : x ∣ y) : R_34_nrm x ∣ R_34_nrm y := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨R_34_nrm c, R_34_nrm_mul x c⟩

theorem R_34_nrm_nonneg (x : R_34) : 0 ≤ R_34_nrm x := by
  rw [R_34_nrm]
  nlinarith [sq_nonneg (2 * R_34_p x + R_34_q x), sq_nonneg (R_34_q x)]

theorem R_34_nrm_intCast (n : ℤ) : R_34_nrm ((n : ℤ) : R_34) = n ^ 2 := by
  have h : ((n : ℤ) : R_34) = ((n : ℤ) : R_34) + ((0 : ℤ) : R_34) * R_34_alpha := by simp
  conv_lhs => rw [h]
  rw [R_34_nrm_eq]
  ring

theorem R_34_nrm_one : R_34_nrm (1 : R_34) = 1 := by
  have h : (1 : R_34) = ((1 : ℤ) : R_34) := by norm_num
  rw [h, R_34_nrm_intCast]
  norm_num

theorem R_34_isUnit_of_nrm_eq_one {x : R_34} (h : R_34_nrm x = 1) : IsUnit x := by
  refine IsUnit.of_mul_eq_one (R_34_conj x) ?_
  rw [← R_34_nrm_cast, h]
  norm_num

theorem R_34_nrm_eq_one_of_isUnit {x : R_34} (h : IsUnit x) : R_34_nrm x = 1 := by
  obtain ⟨u, rfl⟩ := h
  have h1 : R_34_nrm ((u : R_34)) * R_34_nrm ((↑u⁻¹ : R_34)) = 1 := by
    rw [← R_34_nrm_mul]
    have : (u : R_34) * (↑u⁻¹ : R_34) = 1 := u.mul_inv
    rw [this, R_34_nrm_one]
  exact Int.eq_one_of_dvd_one (R_34_nrm_nonneg _) ⟨_, h1.symm⟩

/-- **The units of `ℤ[(1+√−19)/2]` are `±1`.** -/
theorem R_34_isUnit_iff {x : R_34} : IsUnit x ↔ (x = 1 ∨ x = -1) := by
  constructor
  · intro hx
    have hn := R_34_nrm_eq_one_of_isUnit hx
    rw [R_34_nrm] at hn
    set p := R_34_p x with hp
    set q := R_34_q x with hq
    have hq0 : q = 0 := by nlinarith [sq_nonneg (2 * p + q), sq_nonneg q]
    have hp2 : (p - 1) * (p + 1) = 0 := by rw [hq0] at hn; nlinarith
    have hx' := R_34_coord_spec x
    rw [← hp, ← hq, hq0] at hx'
    rcases mul_eq_zero.mp hp2 with h | h
    · left
      have : p = 1 := by omega
      rw [hx', this]
      norm_num
    · right
      have : p = -1 := by omega
      rw [hx', this]
      norm_num
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact (isUnit_one (M := R_34)).neg

/-! ### Motzkin's criterion -/

theorem R_34_two_ne_zero : (2 : R_34) ≠ 0 := by
  intro h
  have h2 : ((2 : ℤ) : R_34) = ((0 : ℤ) : R_34) := by push_cast; simpa using h
  have := R_34_intCast_injective h2
  norm_num at this

theorem R_34_two_not_isUnit : ¬ IsUnit (2 : R_34) := by
  intro h
  have hn := R_34_nrm_eq_one_of_isUnit h
  have h2 : (2 : R_34) = ((2 : ℤ) : R_34) := by norm_num
  rw [h2, R_34_nrm_intCast] at hn
  norm_num at hn

/-- **`ℤ[(1+√−19)/2]` carries no Euclidean structure.** -/
theorem not_isEuclideanDomain_R_34 : ¬ Nonempty (IsEuclideanDomain R_34) := by
  rintro ⟨E⟩
  classical
  obtain ⟨u, huS, hmin⟩ :=
    E.r_wellFounded.has_min {x : R_34 | x ≠ 0 ∧ ¬ IsUnit x}
      ⟨2, R_34_two_ne_zero, R_34_two_not_isUnit⟩
  obtain ⟨hu0, huu⟩ := huS
  -- `u` is a universal side divisor
  have hkey : ∀ x : R_34, ∃ z : R_34, (z = 0 ∨ z = 1 ∨ z = -1) ∧ u ∣ (x - z) := by
    intro x
    refine ⟨E.remainder x u, ?_, ?_⟩
    · by_cases hz : E.remainder x u = 0
      · exact Or.inl hz
      · have : ¬ (E.remainder x u ≠ 0 ∧ ¬ IsUnit (E.remainder x u)) :=
          fun hc => hmin (E.remainder x u) hc (E.remainder_lt x hu0)
        have hunit : IsUnit (E.remainder x u) := by tauto
        exact Or.inr (R_34_isUnit_iff.mp hunit)
    · refine ⟨E.quotient x u, ?_⟩
      have := E.quotient_mul_add_remainder_eq x u
      linear_combination -this
  -- from `x = 2`
  obtain ⟨z₁, hz₁, hd₁⟩ := hkey 2
  have hA : R_34_nrm u ∣ 4 ∨ R_34_nrm u ∣ 1 ∨ R_34_nrm u ∣ 9 := by
    have hdv := R_34_nrm_dvd hd₁
    rcases hz₁ with rfl | rfl | rfl
    · left
      have h2 : (2 : R_34) - 0 = ((2 : ℤ) : R_34) := by norm_num
      rw [h2, R_34_nrm_intCast] at hdv
      norm_num at hdv
      exact hdv
    · right; left
      have h2 : (2 : R_34) - 1 = ((1 : ℤ) : R_34) := by norm_num
      rw [h2, R_34_nrm_intCast] at hdv
      norm_num at hdv
      exact hdv
    · right; right
      have h2 : (2 : R_34) - (-1) = ((3 : ℤ) : R_34) := by norm_num
      rw [h2, R_34_nrm_intCast] at hdv
      norm_num at hdv
      exact hdv
  -- from `x = α`
  obtain ⟨z₂, hz₂, hd₂⟩ := hkey R_34_alpha
  have hB : R_34_nrm u ∣ 5 ∨ R_34_nrm u ∣ 7 := by
    have hdv := R_34_nrm_dvd hd₂
    rcases hz₂ with rfl | rfl | rfl
    · left
      have h2 : R_34_alpha - 0 = ((0 : ℤ) : R_34) + ((1 : ℤ) : R_34) * R_34_alpha := by
        push_cast; ring
      rw [h2, R_34_nrm_eq] at hdv
      norm_num at hdv
      exact hdv
    · left
      have h2 : R_34_alpha - 1 = ((-1 : ℤ) : R_34) + ((1 : ℤ) : R_34) * R_34_alpha := by
        push_cast; ring
      rw [h2, R_34_nrm_eq] at hdv
      norm_num at hdv
      exact hdv
    · right
      have h2 : R_34_alpha - (-1) = ((1 : ℤ) : R_34) + ((1 : ℤ) : R_34) * R_34_alpha := by
        push_cast; ring
      rw [h2, R_34_nrm_eq] at hdv
      norm_num at hdv
      exact hdv
  -- the six pairs are coprime
  have hone : R_34_nrm u ∣ 1 := by
    rcases hA with h1 | h1 | h1 <;> rcases hB with h2 | h2
    · have := dvd_sub h2 h1; norm_num at this; exact this
    · have := dvd_sub (h1.mul_left 2) h2; norm_num at this; exact this
    · exact h1
    · exact h1
    · have := dvd_sub (h2.mul_left 2) h1; norm_num at this; exact this
    · have := dvd_sub (h2.mul_left 4) (h1.mul_left 3); norm_num at this; exact this
  exact huu (R_34_isUnit_of_nrm_eq_one (Int.eq_one_of_dvd_one (R_34_nrm_nonneg u) hone))

/-- DART records `PROP_000113` (Euclidean domain) as **false** for `RING_000034`. -/
@[dart_ring_property]
theorem not_P_113_R_34 : ¬ P_113 R_34 := by
  rintro ⟨hcomm, hE, -⟩
  exact not_isEuclideanDomain_R_34 ⟨hE⟩

end DartLean
