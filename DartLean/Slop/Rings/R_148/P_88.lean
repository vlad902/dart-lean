module

public import DartLean.Slop.Rings.R_148.Coeff
public import DartLean.Slop.Rings.R_148.Nil
public import DartLean.Slop.Rings.R_148.P_163
public import DartLean.Slop.Divisibility.NotAccPrincipal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Failure of ACC on principal ideals for the progression ring -/

@[expose] public section

namespace DartLean.R_148.Accp

/-! ## The recurrence for Ram's principal ideal chain -/

section Recurrence

variable {T M : Type*} [CommRing T] [AddCommGroup M] [Module T M]
variable {x : ℕ → T} {e : ℕ → M}

private theorem consecutive_zeros
    (recurrence : ∀ j, 0 < j → e (j + 2) = e j + x (j + 1) • e (j + 1))
    {p : T} {L : ℕ} (hL : 0 < L)
    (h₀ : p • e L = 0) (h₁ : p • e (L + 1) = 0) :
    ∀ j, 0 < j → p • e j = 0 := by
  have step (j : ℕ) (hj : 0 < j) :
      p • e (j + 2) = p • e j + x (j + 1) • (p • e (j + 1)) := by
    rw [recurrence j hj, smul_add, smul_comm p]
  have backward (k : ℕ) (hk : k < L) :
      p • e (L - k) = 0 ∧ p • e (L - k + 1) = 0 := by
    induction k with
    | zero => simpa using And.intro h₀ h₁
    | succ k ih =>
      have ⟨ha, hb⟩ := ih (by omega)
      have hs := step (L - (k + 1)) (by omega)
      rw [show L - (k + 1) + 2 = L - k + 1 by omega,
        show L - (k + 1) + 1 = L - k by omega, ha, hb, smul_zero, add_zero] at hs
      exact ⟨hs.symm, by simpa only [show L - (k + 1) + 1 = L - k by omega] using ha⟩
  have forward (k : ℕ) :
      p • e (L + k) = 0 ∧ p • e (L + k + 1) = 0 := by
    induction k with
    | zero => simpa using And.intro h₀ h₁
    | succ k ih =>
      exact ⟨ih.2, by rw [show L + (k + 1) + 1 = L + k + 2 by omega,
        step (L + k) (by omega), ih.1, ih.2, smul_zero, add_zero]⟩
  intro j hj
  by_cases h : j < L
  · have hb := (backward (L - j) (by omega)).1
    rwa [show L - (L - j) = j by omega] at hb
  · have hf := (forward (j - L)).1
    rwa [show L + (j - L) = j by omega] at hf

private theorem extend_active
    (recurrence : ∀ j, 0 < j → e (j + 2) = e j + x (j + 1) • e (j + 1))
    {p : T} {L U : ℕ} (hL : 0 < L) (hLU : L < U) (parity : L % 2 ≠ U % 2)
    (lower : p • e L = 0) (upper : p • e U = 0)
    (active : ∃ j, 0 < j ∧ p • e j ≠ 0) :
    ∃ b c, L < b ∧ b < c ∧ c < U ∧ b % 2 ≠ c % 2 ∧
      ∃ j, 0 < j ∧ (p * x b * x c) • e j ≠ 0 := by
  by_contra! h
  have cross (i k j : ℕ) (hi : L < i) (hi' : i < U) (hk : L < k) (hk' : k < U)
      (hp : i % 2 ≠ k % 2) (hj : 0 < j) : (x i * p * x k) • e j = 0 := by
    rcases lt_or_gt_of_ne (show i ≠ k by omega) with hik | hki
    · convert h i k hi hik hk' hp j hj using 2; ac_rfl
    · convert h k i hk hki hi' hp.symm j hj using 2; ac_rfl
  have same (i : ℕ) (hi : L < i) (hi' : i < U) (hpi : i % 2 = L % 2) :
      ∀ j, L ≤ j → j ≤ U → j % 2 = L % 2 → (x i * p) • e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hlow hu hpj
      by_cases hj : j = L
      · rw [hj, mul_smul, lower, smul_zero]
      · have hj₂ : j = (j - 2) + 2 := by omega
        have hj₁ : j - 2 + 1 = j - 1 := by omega
        have hs := recurrence (j - 2) (by omega)
        rw [← hj₂, hj₁] at hs
        rw [hs, smul_add, ← mul_smul, cross i (j - 1) (j - 1) hi hi'
          (by omega) (by omega) (by omega) (by omega),
          ih (j - 2) (by omega) (by omega) (by omega) (by omega), add_zero]
  have other : ∀ j, L < j → j ≤ U → j % 2 = U % 2 → p • e j = p • e (L + 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hlow hu hpj
      by_cases hj : j = L + 1
      · simp [hj]
      · have hj₂ : j = (j - 2) + 2 := by omega
        have hj₁ : j - 2 + 1 = j - 1 := by omega
        have hs := recurrence (j - 2) (by omega)
        rw [← hj₂, hj₁] at hs
        rw [hs, smul_add, ← mul_smul, mul_comm p,
          same (j - 1) (by omega) (by omega) (by omega) (j - 1)
            (by omega) (by omega) (by omega), add_zero]
        exact ih (j - 2) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨j, hj, hj'⟩ := active
  exact hj' (consecutive_zeros recurrence hL lower ((other U hLU le_rfl rfl).symm.trans upper) j hj)

variable (progression : ∀ k a : ℕ, 0 < a →
  (x k * x (k + a)) • e (k + 2 * a) = 0)
variable (recurrence : ∀ j, 0 < j → e (j + 2) = e j + x (j + 1) • e (j + 1))

include progression recurrence in
/-- An opposite-parity pair with a later marker annihilates the positive rows. -/
private theorem later_marker_annihilates {b c N : ℕ} (hbc : b < c) (hcN : c < N)
    (parity : b % 2 ≠ c % 2) (j : ℕ) (hj : 0 < j) :
    (x b * x c * x N) • e j = 0 := by
  classical
  by_contra! active
  let witness (D : ℕ) := ∃ p : T, ∃ b c N : ℕ, b < c ∧ c < N ∧
    b % 2 ≠ c % 2 ∧ D = c - b ∧
    ∃ j, 0 < j ∧ (p * (x b * x c * x N)) • e j ≠ 0
  have ex : ∃ D, witness D := ⟨c - b, 1, b, c, N, hbc, hcN, parity, rfl, j, hj, by simpa⟩
  have extend {p : T} {b c N : ℕ} (hbc : b < c) (hcN : c < N)
      (hp : b % 2 ≠ c % 2) (ha : ∃ j, 0 < j ∧ (p * (x b * x c * x N)) • e j ≠ 0) :=
    extend_active recurrence (L := 2 * N - c) (U := 2 * N - b)
      (by omega) (by omega) (by omega)
      (by
        have hz := progression c (N - c) (by omega)
        rw [show c + (N - c) = N by omega, show c + 2 * (N - c) = 2 * N - c by omega] at hz
        rw [show p * (x b * x c * x N) = (p * x b) * (x c * x N) by ac_rfl,
          mul_smul, hz, smul_zero])
      (by
        have hz := progression b (N - b) (by omega)
        rw [show b + (N - b) = N by omega, show b + 2 * (N - b) = 2 * N - b by omega] at hz
        rw [show p * (x b * x c * x N) = (p * x c) * (x b * x N) by ac_rfl,
          mul_smul, hz, smul_zero])
      ha
  obtain ⟨p, b, c, N, hbc, hcN, hp, hD, ha⟩ := Nat.find_spec ex
  obtain ⟨b', c', hb', hb'c', hc', hp', ha'⟩ := extend hbc hcN hp ha
  have hacc : ∃ j, 0 < j ∧
      ((p * x N * x b') * (x b * x c * x c')) • e j ≠ 0 := by
    convert ha' using 4; ac_rfl
  obtain ⟨b'', c'', hb'', _, _, _, ha''⟩ := extend hbc (by omega : c < c') hp hacc
  have hsmall : witness (c' - b') := by
    refine ⟨p * x N * x b * x c * x c'', b', c', b'', hb'c', by omega, hp', rfl, ?_⟩
    convert ha'' using 4; ac_rfl
  exact (Nat.find_min ex (show c' - b' < Nat.find ex by omega)) hsmall

include progression recurrence in
/-- The two surviving markers determine the recurrence in the quotient. -/
private theorem two_markers {d : ℕ} (hd : 3 ≤ d) (hdodd : d % 2 = 1)
    (reset : ∀ t, t < 2 * d → t ≠ d → (x t * x d) • e (2 * d - t) = 0)
    (zeroRow : (x d * x (2 * d)) • e 0 = 0)
    (unitAction : ∀ v : M, (x d * x (2 * d)) • v = -v) :
    e 0 = 0 ∧ e 2 = 0 ∧ ∀ t j, 0 < t → t ≠ d → t ≠ 2 * d → x t • e j = 0 := by
  have cancel (v : M) (h : (x d * x (2 * d)) • v = 0) : v = 0 := by
    simpa [unitAction] using h
  have ev₀ := cancel _ zeroRow
  have cancel_d (v : M) (h : x d • v = 0) : v = 0 := by
    apply cancel
    rw [mul_comm, mul_smul, h, smul_zero]
  have cancel_dd (v : M) (h : x (2 * d) • v = 0) : v = 0 := by
    apply cancel
    rw [mul_smul, h, smul_zero]
  have large (t j : ℕ) (ht : 2 * d < t) (hj : 0 < j) : x t • e j = 0 := by
    apply cancel
    rw [← mul_smul]
    exact later_marker_annihilates progression recurrence (b := d) (c := 2 * d) (N := t)
      (by omega) ht (by omega) j hj
  have even (t j : ℕ) (ht : 0 < t) (ht' : t < 2 * d) (hp : t % 2 = 0) (hj : 0 < j) :
      x t • e j = 0 := by
    apply cancel
    rw [← mul_smul]
    rcases lt_or_gt_of_ne (show t ≠ d by omega) with h | h
    · rw [show x d * x (2 * d) * x t = x t * x d * x (2 * d) by ac_rfl]
      exact later_marker_annihilates progression recurrence h (by omega) (by omega) j hj
    · rw [show x d * x (2 * d) * x t = x d * x t * x (2 * d) by ac_rfl]
      exact later_marker_annihilates progression recurrence h ht' (by omega) j hj
  have smallOdd (j : ℕ) (hj : j < 2 * d) (hp : j % 2 = 1) : e j = e 1 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j = 1
      · simp [h]
      · have hs := recurrence (j - 2) (by omega)
        rw [show j - 2 + 2 = j by omega,
          even (j - 2 + 1) (j - 2 + 1) (by omega) (by omega) (by omega) (by omega), add_zero] at hs
        exact hs.trans (ih (j - 2) (by omega) (by omega) (by omega))
  have odd (t : ℕ) (ht : t < 2 * d) (hp : t % 2 = 1) (hne : t ≠ d) : x t • e 1 = 0 := by
    apply cancel_d
    have hz := reset t ht hne
    rwa [smallOdd _ (by omega) (by omega), mul_comm, mul_smul] at hz
  have evenRow (j : ℕ) (hj : 0 < j) (hj' : j ≤ 2 * d) (hp : j % 2 = 0) :
      e j = e 2 + if d < j then x d • e 1 else 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j = 2
      · simp [h, show ¬ d < 2 by omega]
      · have hs := recurrence (j - 2) (by omega)
        rw [show j - 2 + 2 = j by omega, ih (j - 2) (by omega) (by omega) (by omega) (by omega),
          smallOdd (j - 2 + 1) (by omega) (by omega)] at hs
        by_cases hit : j - 2 + 1 = d
        · simpa [hit, show ¬ d < j - 2 by omega, show d < j by omega] using hs
        · rw [odd _ (by omega) (by omega) hit, add_zero] at hs
          by_cases hlt : d < j
          · simpa [hlt, show d < j - 2 by omega] using hs
          · simpa [hlt, show ¬ d < j - 2 by omega] using hs
  have lastOdd (j : ℕ) (hj : 2 * d < j) (hp : j % 2 = 1) :
      e j = e 1 + x (2 * d) • e (2 * d) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hs := recurrence (j - 2) (by omega)
      rw [show j - 2 + 2 = j by omega] at hs
      by_cases h : j = 2 * d + 1
      · rw [show j - 2 + 1 = 2 * d by omega, smallOdd (j - 2) (by omega) (by omega)] at hs
        exact hs
      · rw [large (j - 2 + 1) (j - 2 + 1) (by omega) (by omega), add_zero] at hs
        exact hs.trans (ih (j - 2) (by omega) (by omega) (by omega))
  have hz := progression d d (by omega)
  rw [show d + d = 2 * d by omega, show d + 2 * d = 3 * d by omega] at hz
  have hlast := cancel _ hz
  rw [lastOdd (3 * d) (by omega) (by omega), evenRow (2 * d) (by omega) le_rfl (by omega),
    ite_eq_left (show d < 2 * d by omega), smul_add, ← mul_smul, mul_comm (x (2 * d)), unitAction,
    add_left_comm, add_neg_cancel, add_zero] at hlast
  have ev₂ := cancel_dd _ hlast
  refine ⟨ev₀, ev₂, ?_⟩
  intro t j ht htd htdd
  by_cases hj : j = 0
  · rw [hj, ev₀, smul_zero]
  apply consecutive_zeros recurrence (L := 1) (p := x t) (by omega) _ (by rw [ev₂, smul_zero]) j
    (by omega)
  by_cases hlarge : 2 * d < t
  · exact large t 1 hlarge (by omega)
  by_cases heven : t % 2 = 0
  · exact even t 1 ht (by omega) heven (by omega)
  · exact odd t (by omega) (by omega) htd

end Recurrence

open _root_.SkewPolynomial

local notation "R" => SkewPolynomial R_158
local notation "ξ" => fun n : ℕ => R_158.x (n : ℤ)
local notation "Y" => (SkewPolynomial.X : R)


private theorem scalar_mul (t : R_158) (f : R) : t • f = C t * f := by
  ext n
  rw [coeff_C_mul]
  rfl

/-- The coefficient module consisting of all left multiples of the constant variable at zero. -/
private noncomputable def E : Submodule R_158 R where
  carrier := {f | ∃ p : R, f = p * C (ξ 0)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, add_mul _ _ _ |>.symm⟩
  smul_mem' := by
    rintro t _ ⟨p, rfl⟩
    exact ⟨C t * p, by rw [scalar_mul, mul_assoc]⟩

/-- The row of degree `j` in the coefficient module. -/
private noncomputable def row (j : ℕ) : E := ⟨Y ^ j * C (ξ 0), Y ^ j, rfl⟩

private theorem row_val (j : ℕ) : (row j : R) = monomial j (ξ j) := by
  change Y ^ j * monomial 0 (ξ 0) = _
  rw [X_pow_mul_monomial, phi_iter_x]
  simp

/-- The starting element of the chain. -/
private noncomputable def seed : E := row 0 + ξ 1 • row 1 - row 2

/-- Left multiplication by a power of the skew-polynomial indeterminate preserves `E`. -/
private noncomputable def shift (j : ℕ) (f : E) : E := by
  refine ⟨Y ^ j * (f : R), ?_⟩
  obtain ⟨p, hp⟩ := f.property
  exact ⟨Y ^ j * p, by rw [hp, mul_assoc]⟩

private theorem shift_val (j : ℕ) (f : E) : (shift j f : R) = Y ^ j * (f : R) := rfl

private theorem shift_seed (j : ℕ) :
    shift j seed = row j + ξ (j + 1) • row (j + 1) - row (j + 2) := by
  apply Subtype.ext
  simp only [shift_val, seed, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, scalar_mul]
  rw [mul_sub, mul_add, row_val, row_val, row_val, row_val, row_val, row_val,
    C_mul_monomial, C_mul_monomial, X_pow_mul_monomial, X_pow_mul_monomial,
    X_pow_mul_monomial, ← RingHom.coe_pow, map_mul, RingHom.coe_pow, phi_iter_x, phi_iter_x, phi_iter_x]
  simp [add_comm]

/-- The scalar used at distance `d`. -/
private noncomputable def marker (d : ℕ) : R_158 := 1 + ξ d * ξ (2 * d)

/-- The positive shifts of the seed generate the coefficient submodule `X R a`. -/
private noncomputable def positiveShifts : Submodule R_158 E :=
  Submodule.span R_158 (Set.range fun j => shift (j + 1) seed)

/-- The submodule by which the coefficient module is quotiented at distance `d`. -/
private noncomputable def relations (d : ℕ) : Submodule R_158 E :=
  positiveShifts ⊔ LinearMap.range (marker d • (LinearMap.id : E →ₗ[R_158] E))

/-- The quotient map at distance `d`. -/
private noncomputable def projection (d : ℕ) : E →ₗ[R_158] E ⧸ relations d := (relations d).mkQ

private theorem progression_product (z a : ℤ) (ha : 0 < a) :
    R_158.x z * R_158.x (z + a) * R_158.x (z + 2 * a) = 0 := by
  rw [R_158.x, R_158.x, R_158.x, ← map_mul, ← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact R_158Ideal_gen z a ha

private theorem row_scalar_zero (t : R_158) (j : ℕ) (h : t * ξ j = 0) : t • row j = 0 := by
  apply Subtype.ext
  simp only [Submodule.coe_smul, Submodule.coe_zero, scalar_mul]
  change C t * (row j : R) = 0
  rw [row_val, C_mul_monomial, h, monomial_zero_right]

private theorem projection_shift_seed_pos (d j : ℕ) (hj : 0 < j) :
    projection d (shift j seed) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (le_sup_left : positiveShifts ≤ relations d)
  apply Submodule.subset_span
  exact ⟨j - 1, by simp only [show j - 1 + 1 = j by omega]⟩

/-- The elementary recurrence applied to the concrete quotient. -/
private theorem projection_rows {d : ℕ} (hd : 3 ≤ d) (hdodd : d % 2 = 1) :
    projection d (row 0) = 0 ∧ projection d (row 2) = 0 ∧
    ∀ t j, 0 < t → t ≠ d → t ≠ 2 * d → ξ t • projection d (row j) = 0 := by
  refine two_markers (x := ξ) (e := fun j => projection d (row j)) ?_ ?_ hd hdodd ?_ ?_ ?_
  · intro k a ha
    have hp := progression_product (k : ℤ) (a : ℤ) (by omega)
    have h : (ξ k * ξ (k + a)) * ξ (k + 2 * a) = 0 := by
      push_cast
      exact hp
    rw [← map_smul, row_scalar_zero _ _ h, map_zero]
  · intro j hj
    have h := projection_shift_seed_pos d j hj
    rw [shift_seed, map_sub, map_add, map_smul, sub_eq_zero] at h
    exact h.symm
  · intro t ht htd
    have hzero : (ξ t * ξ d) * ξ (2 * d - t) = 0 := by
      rcases lt_or_gt_of_ne htd with h | h
      · have hz := progression_product (t : ℤ) ((d : ℤ) - t) (by omega)
        rwa [show (t : ℤ) + ((d : ℤ) - t) = d by omega,
          show (t : ℤ) + 2 * ((d : ℤ) - t) = ((2 * d - t : ℕ) : ℤ) by omega] at hz
      · have h₁ : ((2 * d - t : ℕ) : ℤ) + ((t : ℤ) - d) = d := by omega
        have h₂ : ((2 * d - t : ℕ) : ℤ) + 2 * ((t : ℤ) - d) = t := by omega
        have hz := progression_product ((2 * d - t : ℕ) : ℤ) ((t : ℤ) - d) (by omega)
        rw [h₁, h₂] at hz
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hz
    rw [← map_smul, row_scalar_zero _ _ hzero, map_zero]
  · have hz := progression_product 0 (d : ℤ) (by omega)
    simp only [zero_add] at hz
    have hzero : (ξ d * ξ (2 * d)) * ξ 0 = 0 := by
      push_cast
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hz
    rw [← map_smul, row_scalar_zero _ _ hzero, map_zero]
  · intro v
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (relations d) v
    have hz : projection d (marker d • w) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (le_sup_right : LinearMap.range (marker d • (LinearMap.id : E →ₗ[R_158] E))
        ≤ relations d) (show marker d • w ∈ LinearMap.range _ from ⟨w, rfl⟩)
    rw [map_smul, marker, add_smul, one_smul, add_eq_zero_iff_eq_neg'] at hz
    exact hz

/-- The seed vanishes in the quotient at every odd distance at least three. -/
private theorem projection_seed {d : ℕ} (hd : 3 ≤ d) (hdodd : d % 2 = 1) :
    projection d seed = 0 := by
  obtain ⟨h₀, h₂, hr⟩ := projection_rows hd hdodd
  rw [seed, map_sub, map_add, map_smul, h₀, h₂, hr 1 1 (by omega) (by omega) (by omega)]
  simp

private theorem span_rows : Submodule.span R_158 (Set.range row) = ⊤ := by
  apply eq_top_iff.mpr
  intro f _
  obtain ⟨p, hp⟩ := f.property
  have aux (p : R) : ∀ f : E, (f : R) = p * C (ξ 0) →
      f ∈ Submodule.span R_158 (Set.range row) := by
    refine _root_.SkewPolynomial.induction (motive := fun q => ∀ f : E,
      (f : R) = q * C (ξ 0) → f ∈ Submodule.span R_158 (Set.range row)) p ?_ ?_
    · intro f hf
      have h : f = 0 := Subtype.ext (by simpa using hf)
      rw [h]
      exact Submodule.zero_mem _
    · intro j t q _ _ ih f hf
      let g : E := ⟨q * C (ξ 0), q, rfl⟩
      have he : f = t • row j + g := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_smul, scalar_mul]
        rw [hf, add_mul, ← C_mul_X_pow_eq_monomial, mul_assoc]
        rfl
      rw [he]
      exact Submodule.add_mem _ (Submodule.smul_mem _ t (Submodule.subset_span ⟨j, rfl⟩))
        (ih g rfl)
  exact aux p f hp

/-- All positive variables outside the two marked indices annihilate the quotient. -/
private theorem projection_extra {d : ℕ} (hd : 3 ≤ d) (hdodd : d % 2 = 1)
    {t : ℕ} (ht : 0 < t) (htd : t ≠ d) (htdd : t ≠ 2 * d) (f : E) :
    ξ t • projection d f = 0 := by
  let L : E →ₗ[R_158] E ⧸ relations d := ξ t • projection d
  change f ∈ L.ker
  have h : Submodule.span R_158 (Set.range row) ≤ L.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (projection_rows hd hdodd).2.2 t j ht htd htdd
  rw [span_rows] at h
  exact h Submodule.mem_top

/-- A vanishing class gives the decomposition used in one step of the chain. -/
private theorem decompose {d : ℕ} {f : E} (hf : projection d f = 0) :
    ∃ p : R, p.coeff 0 = 0 ∧ ∃ z : E, (f : R) = p * (seed : R) + C (marker d) * (z : R) := by
  have hy : ∀ g ∈ positiveShifts, ∃ p : R, p.coeff 0 = 0 ∧ (g : R) = p * (seed : R) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨j, rfl⟩
      refine ⟨Y ^ (j + 1), ?_, rfl⟩
      rw [pow_succ, ← DartLean.SkewPolynomial.constantCoeffHom_apply, map_mul]
      simp [DartLean.SkewPolynomial.constantCoeffHom_apply]
    · exact ⟨0, by simp⟩
    · rintro g h _ _ ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
      exact ⟨p + q, by simp [coeff_add, hp, hq], by simp [add_mul, hp', hq']⟩
    · rintro t g _ ⟨p, hp, hp'⟩
      exact ⟨C t * p, by simp [coeff_C_mul, hp], by rw [Submodule.coe_smul, scalar_mul, hp', mul_assoc]⟩
  have hm := (Submodule.Quotient.mk_eq_zero (relations d)).mp hf
  obtain ⟨g, hg, w, ⟨z, rfl⟩, hw⟩ := Submodule.mem_sup.mp hm
  obtain ⟨p, hp, hp'⟩ := hy g hg
  refine ⟨p, hp, z, ?_⟩
  rw [← hw]
  simp [hp', scalar_mul]

/-- Left multiplication by a skew polynomial, viewed as an operation on `E`. -/
private noncomputable def leftMul (p : R) (f : E) : E := by
  refine ⟨p * (f : R), ?_⟩
  obtain ⟨q, hq⟩ := f.property
  exact ⟨p * q, by rw [hq, mul_assoc]⟩

@[simp] private theorem leftMul_val (p : R) (f : E) : (leftMul p f : R) = p * (f : R) := rfl

private theorem shift_leftMul_monomial (m n : ℕ) (t : R_158) (f : E) :
    shift m (leftMul (monomial n t) f) = (SkewPolynomial.φ^[m] t) • shift (n + m) f := by
  apply Subtype.ext
  rw [shift_val, leftMul_val, Submodule.coe_smul, scalar_mul, shift_val, ← mul_assoc,
    X_pow_mul_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc]

/-- Vanishing of all shifts propagates to all left multiples. -/
private theorem projection_shift_leftMul (d m : ℕ) (p : R) (f : E)
    (hf : ∀ j, projection d (shift j f) = 0) :
    projection d (shift m (leftMul p f)) = 0 := by
  refine _root_.SkewPolynomial.induction
    (motive := fun q => projection d (shift m (leftMul q f)) = 0) p ?_ ?_
  · have h : shift m (leftMul 0 f) = 0 := Subtype.ext (by simp [shift_val])
    rw [h, map_zero]
  · intro j t q _ _ ih
    have h : shift m (leftMul (monomial j t + q) f) =
        shift m (leftMul (monomial j t) f) + shift m (leftMul q f) := by
      apply Subtype.ext
      simp only [shift_val, leftMul_val, Submodule.coe_add, add_mul, mul_add]
    rw [h, map_add, ih, add_zero, shift_leftMul_monomial, map_smul, hf, smul_zero]

/-- Shifting an earlier chain equation twists its marker by the given shift. -/
private theorem projection_shift_marker {d d' m : ℕ} (hd : 3 ≤ d) (hdodd : d % 2 = 1)
    (hd' : 3 ≤ d') (hne : d' ≠ d) (f : E) :
    projection d (shift m (leftMul (C (marker d')) f)) = projection d (shift m f) := by
  change projection d (shift m (leftMul (monomial 0 (marker d')) f)) = _
  rw [shift_leftMul_monomial, zero_add, map_smul, marker, ← RingHom.coe_pow, map_add, map_one,
    RingHom.coe_pow, phi_iter_xx, add_smul, one_smul, add_eq_left]
  have hidx : R_158.x ((d' : ℤ) + m) * R_158.x (((2 * d' : ℕ) : ℤ) + m) =
      ξ (d' + m) * ξ (2 * d' + m) := by push_cast; rfl
  rw [hidx, mul_smul]
  by_cases h : d' + m = d ∨ d' + m = 2 * d
  · have ha : 2 * d' + m ≠ d := by omega
    have hb : 2 * d' + m ≠ 2 * d := by omega
    rw [projection_extra hd hdodd (by omega) ha hb, smul_zero]
  · have ha : d' + m ≠ d := by omega
    have hb : d' + m ≠ 2 * d := by omega
    rw [smul_comm, projection_extra hd hdodd (by omega) ha hb, smul_zero]

private theorem projection_shift_seed {d : ℕ} (hd : 3 ≤ d) (hdodd : d % 2 = 1)
    (m : ℕ) : projection d (shift m seed) = 0 := by
  cases m with
  | zero =>
    have h : shift 0 seed = seed := Subtype.ext (by simp [shift_val])
    rw [h]
    exact projection_seed hd hdodd
  | succ m => exact projection_shift_seed_pos d (m + 1) (by omega)

/-! ## Construction and strictness of the chain -/

private theorem constantCoeff_mul (p q : R) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 :=
  map_mul (DartLean.SkewPolynomial.constantCoeffHom : R →+* R_158) p q

private theorem leftMul_add (p q : R) (f : E) :
    leftMul (p + q) f = leftMul p f + leftMul q f :=
  Subtype.ext (add_mul p q (f : R))

private theorem shift_add (m : ℕ) (f g : E) : shift m (f + g) = shift m f + shift m g :=
  Subtype.ext (mul_add _ _ _)

private theorem leftMul_one (f : E) : leftMul 1 f = f := Subtype.ext (one_mul _)
private theorem shift_zero (f : E) : shift 0 f = f :=
  Subtype.ext (by simp [shift_val])

private def distance (i : ℕ) : ℕ := 2 * i + 3

/-- At stage `i`, all shifts vanish in every quotient with a distance still to be used. -/
private structure Stage (i : ℕ) where
  elem : E
  factor : R
  factor_mul : (seed : R) = factor * (elem : R)
  vanish : ∀ k ≥ i, ∀ m, projection (distance k) (shift m elem) = 0

private theorem step_exists (i : ℕ) (s : Stage i) :
    ∃ (next : Stage (i + 1)) (n : R),
      n.coeff 0 = 0 ∧ IsUnit (1 + n) ∧
        leftMul (C (marker (distance i))) next.elem = leftMul (1 + n) s.elem := by
  obtain ⟨p, hp, z, hz⟩ := decompose (d := distance i) (f := s.elem) (by
    simpa only [shift_zero] using s.vanish i le_rfl 0)
  let t := ξ (distance i) * ξ (2 * distance i)
  let n : R := C t * p * s.factor
  let b := z + leftMul p seed
  have hn : n.coeff 0 = 0 := by simp [n, constantCoeff_mul, hp]
  have hu : IsUnit (1 + n) := by
    apply IsNilpotent.isUnit_one_add
    apply isNilpotent_of_constantCoeff hn
    intro q
    change constantCoeffQuot ((C t * p * s.factor).coeff q) = 0
    rw [mul_assoc, coeff_C_mul, map_mul]
    simp [t, R_158.x]
  obtain ⟨u, hu⟩ := hu
  have he : leftMul (C (marker (distance i))) b = leftMul (1 + n) s.elem := by
    apply Subtype.ext
    change C (1 + t) * ((z : R) + p * (seed : R)) = (1 + C t * p * s.factor) * (s.elem : R)
    rw [add_mul (1 : R)]
    rw [show (C t * p * s.factor) * (s.elem : R) = C t * (p * (seed : R)) by
      simp only [mul_assoc, ← s.factor_mul]]
    rw [one_mul, hz]
    change C (1 + t) * ((z : R) + p * (seed : R)) =
      p * (seed : R) + C (1 + t) * (z : R) + C t * (p * (seed : R))
    simp only [map_add, C_1, add_mul, one_mul, mul_add]
    ac_rfl
  have hdiv : (s.elem : R) = ((↑u⁻¹ : R) * C (marker (distance i))) * (b : R) := by
    have hh := congrArg Subtype.val he
    change C (marker (distance i)) * (b : R) = (1 + n) * (s.elem : R) at hh
    rw [mul_assoc, hh, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  have hfactor : (seed : R) = (s.factor * ((↑u⁻¹ : R) * C (marker (distance i)))) * (b : R) := by
    rw [mul_assoc, ← hdiv, s.factor_mul]
  refine ⟨⟨b, _, hfactor, ?_⟩, n, hn, ⟨u, hu⟩, he⟩
  intro k hk m
  have hh := congrArg (fun f => projection (distance k) (shift m f)) he
  change projection (distance k) (shift m (leftMul (C (marker (distance i))) b)) =
    projection (distance k) (shift m (leftMul (1 + n) s.elem)) at hh
  rw [projection_shift_marker (m := m) (by unfold distance; omega)
    (by unfold distance; omega) (by unfold distance; omega) (by unfold distance; omega),
    leftMul_add, leftMul_one] at hh
  simp only [shift_add, map_add, s.vanish k (by omega) m,
    projection_shift_leftMul _ _ _ _ (s.vanish k (by omega)), add_zero] at hh
  exact hh

private noncomputable def initial : Stage 0 :=
  ⟨seed, 1, (one_mul _).symm, fun k _ m =>
    projection_shift_seed (by unfold distance; omega) (by unfold distance; omega) m⟩

private noncomputable def stages : (i : ℕ) → Stage i
  | 0 => initial
  | i + 1 => (step_exists i (stages i)).choose

private theorem stages_step (i : ℕ) :
    ∃ n : R, n.coeff 0 = 0 ∧ IsUnit (1 + n) ∧
        leftMul (C (marker (distance i))) (stages (i + 1)).elem =
          leftMul (1 + n) (stages i).elem :=
  (step_exists i (stages i)).choose_spec


open Polynomial in
private noncomputable def assignment (d : ℕ) (j : ℤ) : ℚ[X] :=
  if j = (d : ℤ) then X else if j = (2 * d : ℤ) then 1 else 0

private theorem assignment_hyp (d : ℕ) (z a : ℤ) (ha : 0 < a) :
    assignment d z = 0 ∨ assignment d (z + a) = 0 ∨ assignment d (z + 2 * a) = 0 := by
  by_contra h
  push Not at h
  simp only [assignment] at h
  split_ifs at h <;> simp at h
  all_goals omega

private noncomputable def specialize (d : ℕ) : R_158 →+* Polynomial ℚ :=
  lift (assignment d) (assignment_hyp d)

private theorem specialize_x (d : ℕ) (j : ℤ) :
    specialize d (R_158.x j) = assignment d j := by
  simp [specialize, R_158.x]

private theorem face {d j : ℕ} (hodd : d % 2 = 1) (hj : j ≠ 0) (hj' : j ≠ 3 * d)
    (z a : ℤ) (ha : 0 < a)
    (h₁ : z = d ∨ z = (2 * d : ℤ) ∨ z = j)
    (h₂ : z + a = d ∨ z + a = (2 * d : ℤ) ∨ z + a = j)
    (h₃ : z + 2 * a = d ∨ z + 2 * a = (2 * d : ℤ) ∨ z + 2 * a = j) : False := by
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ | h₃ <;> omega

/-- Give the row variable its own indeterminate before specializing it to zero. -/
private theorem specialize_annihilator {d j : ℕ} (hodd : d % 2 = 1)
    (hj : j ≠ 0) (hj' : j ≠ 3 * d) {t : R_158} (ht : t * ξ j = 0) :
    specialize d t = 0 := by
  by_cases h : j = d ∨ j = 2 * d
  · have hh : specialize d (ξ j) ≠ 0 := by
      rcases h with rfl | rfl
      · rw [specialize_x]
        simp [assignment]
      · rw [specialize_x]
        simp [assignment, show (2 * d : ℤ) ≠ d by omega]
    exact (mul_eq_zero.mp (by simpa only [map_mul, map_zero] using congrArg (specialize d) ht)).resolve_right hh
  let v : ℤ → Polynomial (Polynomial ℚ) :=
    fun k => if k = (j : ℤ) then Polynomial.X else Polynomial.C (assignment d k)
  have hv : ∀ z a : ℤ, 0 < a → v z = 0 ∨ v (z + a) = 0 ∨ v (z + 2 * a) = 0 := by
    apply aeval_hyp_of_support v {k | k = d ∨ k = (2 * d : ℤ) ∨ k = j}
    · intro k hk
      simp only [Set.mem_ofPred_eq, not_or] at hk
      simp [v, assignment, hk.1, hk.2.1, hk.2.2]
    · intro z a ha hs
      exact face hodd hj hj' z a ha hs.1 hs.2.1 hs.2.2
  have hx : lift v hv (ξ j) = Polynomial.X := by simp [v, R_158.x]
  have hzero : lift v hv t = 0 := by
    have hh := congrArg (lift v hv) ht
    rw [map_mul, hx, map_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right Polynomial.X_ne_zero
  have hh : (Polynomial.evalRingHom 0).comp (lift v hv) = specialize d := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change Polynomial.eval 0 (lift v hv (R_158.mk (MvPolynomial.C r))) =
        specialize d (R_158.mk (MvPolynomial.C r))
      simp [specialize, ← Polynomial.algebraMap_eq]
    · intro x
      change Polynomial.eval 0 (lift v hv (R_158.mk (MvPolynomial.X x))) =
        specialize d (R_158.x x)
      rw [lift_mk, MvPolynomial.aeval_X, specialize_x]
      by_cases hjx : x = (j : ℤ)
      · subst x
        have h1 : (j : ℤ) ≠ d := by omega
        have h2 : (j : ℤ) ≠ 2 * d := by omega
        simp [v, assignment, h1, h2]
      · simp [v, hjx]
  rw [← hh, RingHom.comp_apply, hzero, map_zero]

/-- Row values for the recurrence with only the markers at `d` and `2 * d`. -/
private noncomputable def weight (d j : ℕ) : Polynomial ℚ :=
  if j = 0 then 0 else
    if j % 2 = 0 then
      if j ≤ d then -(1 + Polynomial.X) else -1
    else if j ≤ 2 * d then 1 else 0

private theorem weight_rel {d : ℕ} (hd : 3 ≤ d) (hodd : d % 2 = 1) (j : ℕ) :
    weight d j + specialize d (ξ (j + 1)) * weight d (j + 1) - weight d (j + 2) =
      if j = 0 then 1 + Polynomial.X else 0 := by
  rw [specialize_x]
  unfold assignment weight
  split_ifs <;> first | contradiction | omega | ring

private noncomputable def rawProbe (d : ℕ) (p : R) : Polynomial ℚ :=
  p.sum fun j t => specialize d t * weight d j

private theorem rawProbe_add (d : ℕ) (p q : R) :
    rawProbe d (p + q) = rawProbe d p + rawProbe d q := by
  apply sum_add_index <;> intros <;> simp [add_mul]

private theorem rawProbe_smul (d : ℕ) (t : R_158) (p : R) :
    rawProbe d (C t * p) = specialize d t * rawProbe d p := by
  rw [← scalar_mul]
  unfold rawProbe
  rw [sum_smul_index _ _ _ (by intro j; rw [map_zero, zero_mul])]
  simp [sum_def, Finset.mul_sum, mul_assoc]

private theorem rawProbe_cancel {d : ℕ} (hdodd : d % 2 = 1) {p q : R}
    (h : p * C (ξ 0) = q * C (ξ 0)) : rawProbe d p = rawProbe d q := by
  classical
  unfold rawProbe
  let s := p.support ∪ q.support
  rw [sum_eq_of_subset _ (by simp) (s := s) Finset.subset_union_left,
    sum_eq_of_subset _ (by simp) (s := s) Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0 ∨ j = 3 * d
  · have hw : weight d j = 0 := by
      rcases hj with rfl | rfl
      · simp [weight]
      · unfold weight
        split_ifs <;> first | rfl | omega
    simp [hw]
  · have hc := congrArg (fun f : R => f.coeff j) h
    change (p * C (ξ 0)).coeff j = (q * C (ξ 0)).coeff j at hc
    rw [coeff_mul_C, coeff_mul_C, phi_iter_x, Int.natCast_zero, Int.zero_add] at hc
    have ht : (p.coeff j - q.coeff j) * ξ j = 0 := by rw [sub_mul, hc, sub_self]
    have hz := specialize_annihilator hdodd (by omega) (by omega) ht
    rw [map_sub, sub_eq_zero] at hz
    rw [hz]

/-- Evaluate coefficients of a preimage under right multiplication by the variable at zero. -/
private noncomputable def probe (d : ℕ) (f : E) : Polynomial ℚ := rawProbe d f.property.choose

private theorem probe_eq {d : ℕ} (hdodd : d % 2 = 1) {f : E} {p : R}
    (h : (f : R) = p * C (ξ 0)) : probe d f = rawProbe d p :=
  rawProbe_cancel hdodd (f.property.choose_spec.symm.trans h)

private theorem probe_add {d : ℕ} (hdodd : d % 2 = 1) (f g : E) :
    probe d (f + g) = probe d f + probe d g := by
  obtain ⟨p, hp⟩ := f.property
  obtain ⟨q, hq⟩ := g.property
  rw [probe_eq hdodd (f := f) hp, probe_eq hdodd (f := g) hq, ← rawProbe_add]
  apply probe_eq hdodd
  change (f : R) + (g : R) = (p + q) * C (ξ 0)
  rw [hp, hq, add_mul]

private theorem probe_zero {d : ℕ} (hdodd : d % 2 = 1) : probe d 0 = 0 := by
  rw [probe_eq hdodd (f := 0) (p := 0) (by simp)]
  simp [rawProbe]

private theorem probe_sub {d : ℕ} (hdodd : d % 2 = 1) (f g : E) :
    probe d (f - g) = probe d f - probe d g := by
  apply eq_sub_of_add_eq
  rw [← probe_add hdodd, sub_add_cancel]

private theorem probe_smul {d : ℕ} (hdodd : d % 2 = 1) (t : R_158) (f : E) :
    probe d (t • f) = specialize d t * probe d f := by
  obtain ⟨p, hp⟩ := f.property
  rw [probe_eq hdodd hp, ← rawProbe_smul]
  apply probe_eq hdodd
  rw [Submodule.coe_smul, scalar_mul, hp, mul_assoc]

private theorem probe_row {d : ℕ} (hdodd : d % 2 = 1) (j : ℕ) :
    probe d (row j) = weight d j := by
  rw [probe_eq hdodd (p := Y ^ j) rfl]
  simp [rawProbe, X_pow_eq_monomial, sum_monomial_index]

private theorem probe_seed {d : ℕ} (hd : 3 ≤ d) (hdodd : d % 2 = 1) (j : ℕ) :
    probe d (shift j seed) = if j = 0 then 1 + Polynomial.X else 0 := by
  rw [shift_seed, probe_sub hdodd, probe_add hdodd, probe_smul hdodd]
  simp only [probe_row hdodd]
  exact weight_rel hd hdodd j

private theorem probe_shift_leftMul {d : ℕ} (hdodd : d % 2 = 1) (f : E)
    (hf : ∀ j, probe d (shift j f) = if j = 0 then 1 + Polynomial.X else 0)
    (m : ℕ) (p : R) :
    probe d (shift m (leftMul p f)) =
      if m = 0 then specialize d (p.coeff 0) * (1 + Polynomial.X) else 0 := by
  refine _root_.SkewPolynomial.induction (motive := fun q =>
    probe d (shift m (leftMul q f)) =
      if m = 0 then specialize d (q.coeff 0) * (1 + Polynomial.X) else 0) p ?_ ?_
  · have hz : shift m (leftMul 0 f) = 0 := Subtype.ext (by simp [shift_val])
    simp [hz, probe_zero hdodd]
  · intro j t q _ _ ih
    rw [leftMul_add, shift_add, probe_add hdodd, ih, shift_leftMul_monomial, probe_smul hdodd, hf]
    by_cases hm : m = 0
    · subst m
      simp only [Nat.add_zero, ite_true, Function.iterate_zero, id_eq, coeff_add, map_add, add_mul]
      by_cases hj : j = 0
      · subst j
        simp
      · simp [hj, coeff_monomial]
    · simp [hm]

private theorem specialize_shift_marker {d d' m : ℕ} (hd' : 3 ≤ d') (hne : d' ≠ d) :
    specialize d (SkewPolynomial.φ^[m] (marker d')) = 1 := by
  rw [marker, ← RingHom.coe_pow, map_add, map_one, RingHom.coe_pow, phi_iter_xx,
    map_add, map_one, map_mul, specialize_x, specialize_x]
  unfold assignment
  split_ifs <;> first | omega | simp

private theorem probe_shift_marker {d d' m : ℕ} (hdodd : d % 2 = 1)
    (hd' : 3 ≤ d') (hne : d' ≠ d) (f : E) :
    probe d (shift m (leftMul (C (marker d')) f)) = probe d (shift m f) := by
  change probe d (shift m (leftMul (monomial 0 (marker d')) f)) = _
  rw [shift_leftMul_monomial, zero_add, probe_smul hdodd, specialize_shift_marker hd' hne, one_mul]

private theorem probe_stages (k i : ℕ) (hi : i ≤ k) (m : ℕ) :
    probe (distance k) (shift m (stages i).elem) = if m = 0 then 1 + Polynomial.X else 0 := by
  have hd : 3 ≤ distance k := by unfold distance; omega
  have hodd : distance k % 2 = 1 := by unfold distance; omega
  induction i generalizing m with
  | zero => exact probe_seed hd hodd m
  | succ i ih =>
    obtain ⟨n, hn, _, h⟩ := stages_step i
    have hh := congrArg (fun f => probe (distance k) (shift m f)) h
    change probe (distance k) (shift m (leftMul (C (marker (distance i))) (stages (i + 1)).elem)) =
      probe (distance k) (shift m (leftMul (1 + n) (stages i).elem)) at hh
    rw [probe_shift_marker hodd (by unfold distance; omega) (by unfold distance; omega),
      leftMul_add, leftMul_one, shift_add, probe_add hodd, ih (by omega),
      probe_shift_leftMul hodd _ (ih (by omega)), hn, map_zero, zero_mul,
      ite_self, add_zero] at hh
    exact hh

private theorem specialize_marker {d : ℕ} (hd : 3 ≤ d) :
    specialize d (marker d) = 1 + Polynomial.X := by
  simp [marker, specialize_x, assignment, show (2 * d : ℤ) ≠ d by omega]

private theorem probe_next (i : ℕ) :
    probe (distance i) (stages (i + 1)).elem = 1 := by
  have hd : 3 ≤ distance i := by unfold distance; omega
  have hodd : distance i % 2 = 1 := by unfold distance; omega
  obtain ⟨n, hn, _, h⟩ := stages_step i
  have hh := congrArg (probe (distance i)) h
  have hscalar : leftMul (C (marker (distance i))) (stages (i + 1)).elem =
      marker (distance i) • (stages (i + 1)).elem :=
    Subtype.ext (scalar_mul _ _).symm
  change probe (distance i) (leftMul (C (marker (distance i))) (stages (i + 1)).elem) =
    probe (distance i) (leftMul (1 + n) (stages i).elem) at hh
  rw [hscalar] at hh
  rw [probe_smul hodd, specialize_marker hd, ← shift_zero (leftMul (1 + n) (stages i).elem),
    probe_shift_leftMul hodd _ (probe_stages i i le_rfl)] at hh
  simp only [ite_true, coeff_add, coeff_one_zero, hn, add_zero, map_one, one_mul] at hh
  apply mul_left_cancel₀ (a := 1 + Polynomial.X)
  · intro h
    have h' := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num at h'
  · simpa only [mul_one] using hh

theorem fails : ¬ P_88.left R_148 := by
  refine not_P_88_of_strict_chain (A := R) (fun i => (stages i).elem.val) ?_ ?_
  · intro i
    obtain ⟨n, _, ⟨u, hu⟩, h⟩ := stages_step i
    refine Ideal.mem_span_singleton'.mpr ⟨(↑u⁻¹ : R) * C (marker (distance i)), ?_⟩
    have hh := congrArg Subtype.val h
    change C (marker (distance i)) * ((stages (i + 1)).elem : R) =
      (1 + n) * ((stages i).elem : R) at hh
    rw [mul_assoc, hh, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  · intro i hi
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hi
    have he : leftMul p (stages i).elem = (stages (i + 1)).elem := Subtype.ext hp
    have hodd : distance i % 2 = 1 := by unfold distance; omega
    have hh := probe_shift_leftMul hodd _ (probe_stages i i le_rfl) 0 p
    rw [shift_zero, he, probe_next] at hh
    have hz := congrArg (Polynomial.eval (-1)) hh
    norm_num [Polynomial.eval_mul] at hz

end DartLean.R_148.Accp

namespace DartLean

/-- The progression ring has an infinite strictly increasing chain of principal left ideals. -/
@[dart_ring_property]
theorem not_P_88_left_R_148 : ¬ P_88.left R_148 := R_148.Accp.fails

/-- The reflection anti-isomorphism transfers the failure to principal right ideals. -/
@[dart_ring_property]
theorem not_P_88_right_R_148 : ¬ P_88.right R_148 := by
  intro h
  let : StarRing R_148 := R_148.starRing
  exact not_P_88_left_R_148 (P_88.well_defined (starRingEquiv : R_148 ≃+* R_148ᵐᵒᵖ).symm h)

end DartLean
