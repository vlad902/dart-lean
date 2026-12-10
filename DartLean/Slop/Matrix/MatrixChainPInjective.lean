module

public import DartLean.Slop.Injectivity.PInjective
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # `M₂(R)` is principally injective over a P-injective commutative chain ring

Let `R` be commutative, with divisibility total (`a ∣ b ∨ b ∣ a`, e.g. a chain ring) and
P-injective (`l(a) ⊆ l(b) ⟹ a ∣ b`, the commutative form of Nicholson–Yousif, *Quasi-Frobenius
Rings*, Lemma 5.1).  Then `M₂(R)` is left (and, by transposition, right) P-injective:

* `MatrixChainPInj.good_conj` — the double-annihilator condition `r(l(A)) = A·M₂(R)` is invariant
  under `A ↦ U A V` for units `U`, `V`;
* `MatrixChainPInj.good_diagonal` — it holds for diagonal matrices, entrywise from P-injectivity of
  `R`;
* `MatrixChainPInj.good` — every `2 × 2` matrix over `R` is `U · diag · V` (an entry dividing all
  others is moved to the corner and the first row and column are cleared), so it holds always;
* `MatrixChainPInj.P_95_left_matrix` — hence `P_95.left (M₂(R))` (`P_95_iff`).

This is the `n = 2` case of the classical fact that `Mₙ(R)` is P-injective whenever every finitely
presented `R`-module is a direct sum of cyclically presented modules `R/aR` with `R/aR`
torsionless — true over a dual commutative chain ring (Warfield).
-/

namespace DartLean

namespace MatrixChainPInj

open Matrix

variable {R : Type*} [CommRing R]

/-- The left P-injectivity condition `r(l(A)) ⊆ A·M₂(R)` at the matrix `A`. -/
def Good (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∀ B : Matrix (Fin 2) (Fin 2) R, (∀ X, X * A = 0 → X * B = 0) → ∃ C, B = A * C

/-- `Good` is invariant under multiplication by units on either side. -/
theorem good_conj {A : Matrix (Fin 2) (Fin 2) R} (hA : Good A) (U V : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    Good ((U : Matrix (Fin 2) (Fin 2) R) * A * (V : Matrix (Fin 2) (Fin 2) R)) := by
  intro B hB
  have h : ∀ X : Matrix (Fin 2) (Fin 2) R, X * A = 0 →
      X * (((U⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) * B) = 0 := by
    intro X hX
    have := hB (X * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R)) (by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc, hX, zero_mul])
    rwa [mul_assoc] at this
  obtain ⟨C, hC⟩ := hA _ h
  refine ⟨((V⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) * C, ?_⟩
  simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [← hC, Units.mul_inv_cancel_left]

/-- `Good` holds for diagonal matrices over a P-injective commutative ring. -/
theorem good_diagonal (hP : ∀ a b : R, (∀ x, x * a = 0 → x * b = 0) → a ∣ b) (d : Fin 2 → R) :
    Good (diagonal d) := by
  intro B hB
  have hdvd : ∀ i k, d i ∣ B i k := by
    intro i k
    refine hP _ _ fun x hx => ?_
    have h1 : single i i x * diagonal d = 0 := by
      ext a b
      simp only [mul_diagonal, single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        exact hx
      · exact zero_mul _
    have := congrFun (congrFun (hB _ h1) i) k
    simpa [single_mul_apply_same] using this
  choose c hc using hdvd
  exact ⟨Matrix.of c, by ext i k; rw [diagonal_mul, of_apply, ← hc]⟩

theorem isUnit_lower (g : R) : IsUnit (!![1, 0; g, 1] : Matrix (Fin 2) (Fin 2) R) := by
  rw [isUnit_iff_isUnit_det, det_fin_two_of]
  simp

theorem isUnit_upper (g : R) : IsUnit (!![1, g; 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
  rw [isUnit_iff_isUnit_det, det_fin_two_of]
  simp

/-- `Good` holds when the corner entry divides the rest of its row and column: clear the first
row and column. -/
theorem good_of_corner (hP : ∀ a b : R, (∀ x, x * a = 0 → x * b = 0) → a ∣ b) {a b c d : R}
    (hb : a ∣ b) (hc : a ∣ c) : Good !![a, b; c, d] := by
  obtain ⟨β, rfl⟩ := hb
  obtain ⟨γ, rfl⟩ := hc
  obtain ⟨U, hU⟩ := isUnit_lower γ
  obtain ⟨V, hV⟩ := isUnit_upper β
  have h := good_conj (good_diagonal hP ![a, d - γ * (a * β)]) U V
  have hdiag : diagonal ![a, d - γ * (a * β)] = !![a, 0; 0, d - γ * (a * β)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hU, hV, hdiag] at h
  convert h using 1
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem isUnit_swap : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) := by
  rw [isUnit_iff_isUnit_det, det_fin_two_of]
  simp

theorem good_of_unit_mul {A : Matrix (Fin 2) (Fin 2) R} {U V : Matrix (Fin 2) (Fin 2) R}
    (hU : IsUnit U) (hV : IsUnit V) (h : Good (U * A * V)) : Good A := by
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  have := good_conj h u⁻¹ v⁻¹
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] at this
  exact this

/-- Two elements have a common divisor among themselves. -/
theorem exists_min (htot : ∀ a b : R, a ∣ b ∨ b ∣ a) (x y : R) :
    ∃ m, (m = x ∨ m = y) ∧ m ∣ x ∧ m ∣ y := by
  rcases htot x y with h | h
  · exact ⟨x, Or.inl rfl, dvd_rfl, h⟩
  · exact ⟨y, Or.inr rfl, h, dvd_rfl⟩

/-- **Every `2 × 2` matrix over a P-injective commutative ring with total divisibility is
`Good`.** -/
theorem good (htot : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (hP : ∀ a b : R, (∀ x, x * a = 0 → x * b = 0) → a ∣ b) (A : Matrix (Fin 2) (Fin 2) R) :
    Good A := by
  rw [eta_fin_two A]
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  obtain ⟨m₁, hm₁, h1a, h1b⟩ := exists_min htot a b
  obtain ⟨m₂, hm₂, h2m, h2c⟩ := exists_min htot m₁ c
  obtain ⟨m, hm, hmm, hmd⟩ := exists_min htot m₂ d
  have ha : m ∣ a := hmm.trans (h2m.trans h1a)
  have hb : m ∣ b := hmm.trans (h2m.trans h1b)
  have hc : m ∣ c := hmm.trans h2c
  have hS := isUnit_swap (R := R)
  have h1 : (IsUnit (1 : Matrix (Fin 2) (Fin 2) R)) := isUnit_one
  have hcases : m = a ∨ m = b ∨ m = c ∨ m = d := by
    rcases hm with rfl | rfl
    · rcases hm₂ with rfl | rfl
      · rcases hm₁ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hcases with rfl | rfl | rfl | rfl
  · exact good_of_corner hP hb hc
  · refine good_of_unit_mul h1 hS ?_
    convert good_of_corner (d := c) hP ha hmd using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · refine good_of_unit_mul hS h1 ?_
    convert good_of_corner (d := b) hP hmd ha using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · refine good_of_unit_mul hS hS ?_
    convert good_of_corner (d := a) hP hc hb using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **`M₂(R)` is left principally injective** for a P-injective commutative ring `R` whose
divisibility relation is total. -/
theorem P_95_left_matrix (htot : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (hP : ∀ a b : R, (∀ x, x * a = 0 → x * b = 0) → a ∣ b) :
    P_95.left (Matrix (Fin 2) (Fin 2) R) :=
  (P_95_iff _).mpr fun A B hB => good htot hP A B hB

/-- **`M₂(R)` is right principally injective** under the same hypotheses: transposition is an
isomorphism `M₂(R) ≃+* M₂(R)ᵐᵒᵖ` for commutative `R`. -/
theorem P_95_right_matrix (htot : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (hP : ∀ a b : R, (∀ x, x * a = 0 → x * b = 0) → a ∣ b) :
    P_95.right (Matrix (Fin 2) (Fin 2) R) :=
  (P_95 : RingProperty).well_defined (Matrix.transposeRingEquiv (Fin 2) R)
    (P_95_left_matrix htot hP)

end MatrixChainPInj

end DartLean
