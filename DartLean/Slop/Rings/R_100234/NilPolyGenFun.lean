module

public import DartLean.Slop.Rings.R_100234.NilPolyTheorem11

@[expose] public section

/-!
# The generating function of the forms `W(n)`

In `K⟨x, y, z⟩[X][Y]` (`X`, `Y` central), the coefficient of `X^a Y^b` in `(x + yX + zY)^N` is
`W(N - a - b, a, b)`, the sum of the words with `N - a - b` letters `x`, `a` letters `y` and `b`
letters `z` (Smoktunowicz, J. Algebra **233** (2000), proof of Theorem 12).  Here the outer
polynomial variable is `X` and the inner one is `Y`:
`Ξ = C (C x + C z · Y) + C (C y) · X`.
-/

namespace DartLean

namespace R_100234

open MonoidAlgebra FA Polynomial

variable {K : Type*} [Field K]

/-- The unit triple `e_i`. -/
def ee (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

theorem cnt_of (i : Fin 3) : cnt (FreeMonoid.of i) = ee i := by
  funext c
  fin_cases i <;> fin_cases c <;> simp [cnt, ee, FreeMonoid.toList_of]

theorem wordsOf_ee (i : Fin 3) : wordsOf (ee i) = {FreeMonoid.of i} := by
  ext w
  rw [mem_wordsOf, Finset.mem_singleton]
  constructor
  · intro h
    have hl : w.toList.length = 1 := by
      have := tot_cnt w
      rw [h] at this
      fin_cases i <;> simp [tot, ee] at this <;> omega
    obtain ⟨c, hc⟩ : ∃ c, w.toList = [c] := List.length_eq_one_iff.mp hl
    have hw : w = FreeMonoid.of c := FreeMonoid.ext (by simpa using hc)
    subst hw
    rw [cnt_of] at h
    have := congrFun h c
    by_contra hne
    have hci : c ≠ i := fun h' => hne (h' ▸ rfl)
    simp [ee, hci] at this
  · rintro rfl; exact cnt_of i

theorem W_ee (i : Fin 3) : W K (ee i) = ofW (FreeMonoid.of i) := by
  simp [W, wordsOf_ee]

theorem T_one : T 1 = Finset.univ.image ee := by
  ext m
  rw [mem_T, Finset.mem_image]
  constructor
  · rintro ⟨h0, ht⟩
    have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
    simp only [tot] at ht
    by_cases hm0 : m 0 = 1
    · refine ⟨0, Finset.mem_univ _, funext fun c => ?_⟩
      fin_cases c <;> simp [ee] <;> omega
    by_cases hm1 : m 1 = 1
    · refine ⟨1, Finset.mem_univ _, funext fun c => ?_⟩
      fin_cases c <;> simp [ee] <;> omega
    · refine ⟨2, Finset.mem_univ _, funext fun c => ?_⟩
      fin_cases c <;> simp [ee] <;> omega
  · rintro ⟨i, -, rfl⟩
    refine ⟨fun c => ?_, ?_⟩
    · simp only [ee, Pi.single_apply]; split_ifs <;> omega
    · fin_cases i <;> simp [tot, ee]

theorem ee_injective : Function.Injective ee := by
  intro i i' h
  have := congrFun h i
  by_contra hne
  simp [ee, Ne.symm hne] at this

/-- First-letter decomposition of `W n`. -/
theorem W_first (N : ℕ) (n : Fin 3 → ℤ) (hn : tot n = 1 + N) :
    W K n = ∑ i : Fin 3, ofW (FreeMonoid.of i) * W K (n - ee i) := by
  rw [W_split 1 N n (by rw [hn]; push_cast; ring), T_one,
    Finset.sum_image fun i _ i' _ h => ee_injective h]
  simp [W_ee]

/-- The generic linear form `x + yX + zY`, with outer variable `X` and inner variable `Y`. -/
noncomputable def Xi (K : Type*) [Field K] : (FA K (Fin 3))[X][X] :=
  C (C (ofW (FreeMonoid.of 0)) + C (ofW (FreeMonoid.of 2)) * X) + C (C (ofW (FreeMonoid.of 1))) * X

/-- The coefficient triple `(N - a - b, a, b)`. -/
def trip (N a b : ℕ) : Fin 3 → ℤ := ![(N : ℤ) - a - b, a, b]

theorem trip_sub_ee0 (N a b : ℕ) : trip (N + 1) a b - ee 0 = trip N a b := by
  funext c; fin_cases c <;> simp [trip, ee]
  ring

theorem trip_sub_ee1 (N a b : ℕ) : trip (N + 1) (a + 1) b - ee 1 = trip N a b := by
  funext c; fin_cases c <;> (simp [trip, ee])

theorem trip_sub_ee2 (N a b : ℕ) : trip (N + 1) a (b + 1) - ee 2 = trip N a b := by
  funext c; fin_cases c <;> simp [trip, ee]
  ring

theorem W_trip_neg1 (N b : ℕ) : W K (trip (N + 1) 0 b - ee 1) = 0 :=
  W_eq_zero_of_neg (i := 1) (by simp [trip, ee])

theorem W_trip_neg2 (N a : ℕ) : W K (trip (N + 1) a 0 - ee 2) = 0 :=
  W_eq_zero_of_neg (i := 2) (by simp [trip, ee])

theorem coeff_Xi_mul (P : (FA K (Fin 3))[X][X]) (a b : ℕ) :
    ((Xi K * P).coeff a).coeff b =
      ofW (FreeMonoid.of 0) * (P.coeff a).coeff b +
      (match b with | 0 => 0 | b' + 1 => ofW (FreeMonoid.of 2) * (P.coeff a).coeff b') +
      (match a with | 0 => 0 | a' + 1 => ofW (FreeMonoid.of 1) * (P.coeff a').coeff b) := by
  have hX : ∀ Q : (FA K (Fin 3))[X][X], C (C (ofW (FreeMonoid.of 1))) * X * Q =
      X * (C (C (ofW (FreeMonoid.of 1))) * Q) := by
    intro Q; rw [← (commute_X _).eq, mul_assoc]
  have hY : ∀ Q : (FA K (Fin 3))[X], C (ofW (FreeMonoid.of 2)) * X * Q =
      X * (C (ofW (FreeMonoid.of 2)) * Q) := by
    intro Q; rw [← (commute_X _).eq, mul_assoc]
  have h1 : (Xi K * P).coeff a = (C (ofW (FreeMonoid.of 0)) + C (ofW (FreeMonoid.of 2)) * X) *
      P.coeff a + (X * (C (C (ofW (FreeMonoid.of 1))) * P)).coeff a := by
    rw [Xi, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hX]
  have h2 : ((C (ofW (FreeMonoid.of 0)) + C (ofW (FreeMonoid.of 2)) * X) * P.coeff a).coeff b =
      ofW (FreeMonoid.of 0) * (P.coeff a).coeff b +
        (X * (C (ofW (FreeMonoid.of 2)) * P.coeff a)).coeff b := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hY]
  rw [h1, Polynomial.coeff_add, h2]
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  · simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  · simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, add_assoc]

/-- **The generating function.** -/
theorem coeff_Xi_pow (N : ℕ) : ∀ a b : ℕ, (((Xi K) ^ N).coeff a).coeff b = W K (trip N a b) := by
  induction N with
  | zero =>
    intro a b
    rcases a with _ | a
    · rcases b with _ | b
      · have : trip 0 0 0 = 0 := by funext c; fin_cases c <;> simp [trip]
        simp [this, W_zero]
      · simp only [pow_zero, coeff_one, Nat.add_one_ne_zero, ↓reduceIte]
        exact (W_eq_zero_of_neg (i := 0) (by simp only [trip, Matrix.cons_val_zero]; omega)).symm
    · simp only [pow_zero, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, Polynomial.coeff_zero]
      exact (W_eq_zero_of_neg (i := 0) (by simp only [trip, Matrix.cons_val_zero]; omega)).symm
  | succ N ih =>
    intro a b
    rw [pow_succ', coeff_Xi_mul, W_first N (trip (N + 1) a b) (by simp [tot, trip]; ring),
      Fin.sum_univ_three]
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [ih, trip_sub_ee0, trip_sub_ee1, trip_sub_ee2, W_trip_neg1, W_trip_neg2,
        mul_zero, add_zero]
    abel

end R_100234

end DartLean
