module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingTheorems.T_158
public import DartLean.Slop.Regular.StablyFinite
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! # `M₂(S)` is not quasi-continuous when `S` has a regular non-unit

For a commutative ring `S` and a non-zero-divisor, non-unit `x ∈ S`, the idempotents
`e = !![1, 0; 0, 0]` and `f = !![1, x; 0, 0]` of `M₂(S)` satisfy `M₂(S)e ⊓ M₂(S)f = 0`, but
`M₂(S)e + M₂(S)f` (all matrices whose second column lies in `xS`) is not a direct summand: a
generating idempotent `E` would satisfy `eE = e` and `fE = f`, forcing `E 1 1 = 1 ∈ xS`.  So the
C3 conjunct of `PROP_000109` (quasi-continuous) fails, and hence (`T_158`) so does `PROP_000106`
(Ikeda–Nakayama).

Applied to `S = ℚ[X]`, `ℚ⟦X⟧` with `x = X`, and `M₂(ℚ)` (semisimple, IN, `P_106_left_R_12`), this
refutes `MP_12`/`MP_14` for `PROP_000106` and `PROP_000109`: `M₂(ℚ)[X] ≅ M₂(ℚ[X])` (`matPolyEquiv`)
and `M₂(ℚ)⟦X⟧ ≅ M₂(ℚ⟦X⟧)` (`matrixPowerSeriesRingEquiv`).  Mohamed–Müller, *Continuous and
Discrete Modules*, LMS LN **147**, §2; Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J.
Algebra **226** (2000). -/

namespace DartLean

universe u

namespace MatrixNotQC

variable {S : Type u} [CommRing S]

/-- `!![1, 0; 0, 0]`. -/
def e₀ : Matrix (Fin 2) (Fin 2) S := Matrix.of ![![1, 0], ![0, 0]]

/-- `!![1, x; 0, 0]`. -/
def f₀ (x : S) : Matrix (Fin 2) (Fin 2) S := Matrix.of ![![1, x], ![0, 0]]

theorem e₀_idem : IsIdempotentElem (e₀ : Matrix (Fin 2) (Fin 2) S) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, Matrix.mul_apply, Fin.sum_univ_two]

theorem f₀_idem (x : S) : IsIdempotentElem (f₀ x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [f₀, Matrix.mul_apply, Fin.sum_univ_two]

theorem mem_span_e₀ {A : Matrix (Fin 2) (Fin 2) S} (h : A ∈ Ideal.span {e₀}) : ∀ i, A i 1 = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
  intro i; simp [e₀, Matrix.mul_apply, Fin.sum_univ_two]

theorem mem_span_f₀ {x : S} {A : Matrix (Fin 2) (Fin 2) S} (h : A ∈ Ideal.span {f₀ x}) :
    ∀ i, A i 1 = A i 0 * x := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
  intro i; simp [f₀, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The engine.** -/
theorem not_P_109 (x : S) (hx : ∀ s, x * s = 0 → s = 0) (hu : ∀ s, x * s ≠ 1) :
    ¬ P_109.left (Matrix (Fin 2) (Fin 2) S) := by
  rintro ⟨-, hC3⟩
  have hinf : Ideal.span {e₀} ⊓ Ideal.span {f₀ x} = (⊥ : Ideal (Matrix (Fin 2) (Fin 2) S)) := by
    refine eq_bot_iff.mpr fun A hA => (Submodule.mem_bot _).mpr ?_
    have h1 := mem_span_e₀ hA.1
    have h2 := mem_span_f₀ hA.2
    have h0 : ∀ i, A i 0 = 0 := fun i => hx _ (by rw [mul_comm, ← h2 i, h1 i])
    ext i j; fin_cases j
    · exact h0 i
    · exact h1 i
  obtain ⟨E, hE, hspan⟩ := (P7.isCompl_iff_eq_span _).mp (hC3 _ _ e₀_idem (f₀_idem x) hinf)
  -- every element of the sum has second column in `xS`
  let Q : Ideal (Matrix (Fin 2) (Fin 2) S) :=
    { carrier := {A | ∀ i, ∃ s, A i 1 = x * s}
      add_mem' := fun {A B} hA hB i => by
        obtain ⟨a, ha⟩ := hA i; obtain ⟨b, hb⟩ := hB i
        exact ⟨a + b, by simp [ha, hb, mul_add]⟩
      zero_mem' := fun i => ⟨0, by simp⟩
      smul_mem' := fun C {A} hA i => by
        obtain ⟨a, ha⟩ := hA 0; obtain ⟨b, hb⟩ := hA 1
        exact ⟨C i 0 * a + C i 1 * b, by
          simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]; ring⟩ }
  have hle : Ideal.span {e₀} ⊔ Ideal.span {f₀ x} ≤ Q := by
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_) <;>
      simp only [Set.singleton_subset_iff, SetLike.mem_coe] <;> intro i
    · exact ⟨0, by fin_cases i <;> simp [e₀]⟩
    · exact ⟨if i = 0 then 1 else 0, by fin_cases i <;> simp [f₀]⟩
  have hEmem : E ∈ Ideal.span {e₀} ⊔ Ideal.span {f₀ x} := by
    rw [hspan]; exact Ideal.mem_span_singleton_self E
  -- `a ∈ span {E}` gives `a * E = a`
  have hfix : ∀ a, a ∈ Ideal.span {e₀} ⊔ Ideal.span {f₀ x} → a * E = a := by
    intro a ha
    rw [hspan] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [mul_assoc, hE.eq]
  have he := hfix e₀ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hf := hfix (f₀ x) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have he00 : E 0 0 = 1 := by
    simpa [e₀, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun he 0) 0
  have he01 : E 0 1 = 0 := by
    simpa [e₀, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun he 0) 1
  have hf01 : E 0 1 + x * E 1 1 = x := by
    simpa [f₀, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hf 0) 1
  have h11 : E 1 1 = 1 := by
    rw [he01, zero_add] at hf01
    have := hx (E 1 1 - 1) (by rw [mul_sub, hf01, mul_one, sub_self])
    exact sub_eq_zero.mp this
  obtain ⟨s, hs⟩ := hle hEmem 1
  exact hu s (by rw [← hs, h11])

theorem not_P_106 (x : S) (hx : ∀ s, x * s = 0 → s = 0) (hu : ∀ s, x * s ≠ 1) :
    ¬ P_106.left (Matrix (Fin 2) (Fin 2) S) := fun h => not_P_109 x hx hu (T_158 h)

/-! ### `S = K[X]` and `S = K⟦X⟧` -/

variable (K : Type u) [CommRing K] [Nontrivial K]

omit [Nontrivial K] in
theorem X_regular_polynomial : ∀ s : Polynomial K, Polynomial.X * s = 0 → s = 0 := fun s hs => by
  ext i
  simpa [Polynomial.coeff_X_mul] using congrArg (·.coeff (i + 1)) hs

theorem X_nonunit_polynomial : ∀ s : Polynomial K, Polynomial.X * s ≠ 1 := fun s hs => by
  simpa using congrArg (·.coeff 0) hs

omit [Nontrivial K] in
theorem X_regular_powerSeries : ∀ s : PowerSeries K, PowerSeries.X * s = 0 → s = 0 :=
  fun s hs => by
    ext i
    simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (i + 1)) hs

theorem X_nonunit_powerSeries : ∀ s : PowerSeries K, PowerSeries.X * s ≠ 1 := fun s hs => by
  simpa using congrArg PowerSeries.constantCoeff hs

/-- `M₂(K)[X]` is not quasi-continuous. -/
theorem not_P_109_polynomial_matrix : ¬ P_109.left (Polynomial (Matrix (Fin 2) (Fin 2) K)) :=
  fun h => not_P_109 _ (X_regular_polynomial K) (X_nonunit_polynomial K)
    (P_109.well_defined (matPolyEquiv (R := K)).symm.toRingEquiv h)

/-- `M₂(K)⟦X⟧` is not quasi-continuous. -/
theorem not_P_109_powerSeries_matrix : ¬ P_109.left (PowerSeries (Matrix (Fin 2) (Fin 2) K)) :=
  fun h => not_P_109 _ (X_regular_powerSeries K) (X_nonunit_powerSeries K)
    (P_109.well_defined (matrixPowerSeriesRingEquiv (Fin 2) K).symm h)

theorem not_P_106_polynomial_matrix : ¬ P_106.left (Polynomial (Matrix (Fin 2) (Fin 2) K)) :=
  fun h => not_P_109_polynomial_matrix K (T_158 h)

theorem not_P_106_powerSeries_matrix : ¬ P_106.left (PowerSeries (Matrix (Fin 2) (Fin 2) K)) :=
  fun h => not_P_109_powerSeries_matrix K (T_158 h)

end MatrixNotQC

end DartLean
