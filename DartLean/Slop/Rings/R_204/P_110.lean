module

public import DartLean.Slop.Matrix.MatrixTwoConnected
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Rings.R_169.Structure
public import DartLean.Slop.Rings.R_204.Def

/-! # `R_204` and `P_110`

Namespace `R_204`: `γ_mul_of_b_mul_eq(_zero)`.
-/

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_204

open _root_.Matrix R_169

/-- In `R_169`, `b₀ x = b₀` forces `γ x = γ`: `F(b₀) = x₀` is a nonzerodivisor of the domain `D`,
so `F x = 1` and `ε x = 1`. -/
theorem γ_mul_of_b_mul_eq {x : R_169} (h : π_169 (X (.b 0)) * x = π_169 (X (.b 0))) :
    γ_R169 * x = γ_R169 := by
  have hF : F x = 1 := by
    have := congrArg F h
    rw [map_mul, F_b] at this
    exact mul_left_cancel₀ (X_ne_zero _) (this.trans (mul_one _).symm)
  rw [γ_mul, ε_eq, hF, map_one, map_one, one_mul]

/-- In `R_169`, `b₀ x = 0` forces `γ x = 0`. -/
theorem γ_mul_of_b_mul_eq_zero {x : R_169} (h : π_169 (X (.b 0)) * x = 0) :
    γ_R169 * x = 0 := by
  have hF : F x = 0 := by
    have := congrArg F h
    rw [map_mul, F_b, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (X_ne_zero _)
  rw [γ_mul, ε_eq, hF, map_zero, map_zero, zero_mul]

end R_204

open R_169 in
/-- **`RING_000204 = M₂(R_169)` is not left CS** (`PROP_000110`).  Take `L = R · b₀E₀₀`.  If `L` is
essential in a summand `D` with `1 = d + d'`, then `b₀E₀₀ d = b₀E₀₀`, so row `0` of `d` is
`(d₀₀, d₀₁)` with `b₀d₀₀ = b₀`, `b₀d₀₁ = 0`; hence `γE₀₀ d = γE₀₀` lies in `D`.  But
`L ⊓ R · γE₀₀ = 0` (column `0` entries lie in `(b₀) ∩ ℚγ = 0`), contradicting essentiality. -/
@[dart_ring_property]
theorem not_P_110_left_R_204 : ¬ P_110.left R_204 := by
  intro h
  set b : R_169 := π_169 (X (.b 0)) with hb
  set Eb : R_204 := (Matrix.single 0 0 b : Matrix (Fin 2) (Fin 2) R_169) with hEb
  set Eg : R_204 := (Matrix.single 0 0 γ_R169 : Matrix (Fin 2) (Fin 2) R_169) with hEg
  have hEb0 : Eb ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp only [hEb, Matrix.single_apply_same] at this
    exact R_169.b_ne_zero 0 this
  have hEg0 : Eg ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp only [hEg, Matrix.single_apply_same] at this
    exact γ_R169_ne_zero this
  obtain ⟨D, ⟨D', hc⟩, hLD, hess⟩ := h (Ideal.span {Eb})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hEb0)
  have h1 : (1 : R_204) ∈ D ⊔ D' := by rw [hc.sup_eq_top]; trivial
  obtain ⟨d, hd, d', hd', hdd⟩ := Submodule.mem_sup.mp h1
  have key : ∀ x ∈ D, x * d = x := by
    intro x hx
    have hxd' : x * d' ∈ D ⊓ D' := by
      refine ⟨?_, D'.mul_mem_left _ hd'⟩
      have : x * d' = x - x * d := by rw [eq_sub_iff_add_eq, add_comm, ← mul_add, hdd, mul_one]
      rw [this]
      exact D.sub_mem hx (D.mul_mem_left _ hd)
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hxd'
    calc x * d = x * (d + d') := by rw [mul_add, hxd', add_zero]
      _ = x := by rw [hdd, mul_one]
  set dm : Matrix (Fin 2) (Fin 2) R_169 := show Matrix (Fin 2) (Fin 2) R_169 from d with hdm
  have hbd : (Matrix.single 0 0 b : Matrix (Fin 2) (Fin 2) R_169) * dm
      = Matrix.single 0 0 b := key _ (hLD (Ideal.subset_span rfl))
  have hd0 : b * dm 0 0 = b := by
    have := congrFun (congrFun hbd 0) 0
    simpa [Matrix.single_mul_apply_same] using this
  have hd1 : b * dm 0 1 = 0 := by
    have := congrFun (congrFun hbd 0) 1
    simpa [Matrix.single_mul_apply_same] using this
  have hgd : Eg * d = Eg := by
    change (Matrix.single 0 0 γ_R169 : Matrix (Fin 2) (Fin 2) R_169) * dm = Matrix.single 0 0 γ_R169
    ext i k
    fin_cases i <;> fin_cases k
    · simp [Matrix.single_mul_apply_same, R_204.γ_mul_of_b_mul_eq hd0]
    · simp [Matrix.single_mul_apply_same, R_204.γ_mul_of_b_mul_eq_zero hd1]
    · simp [Matrix.single_mul_apply_of_ne]
    · simp [Matrix.single_mul_apply_of_ne]
  have hgD : Eg ∈ D := hgd ▸ D.mul_mem_left Eg hd
  refine hess (Ideal.span {Eg}) ((Ideal.span_singleton_le_iff_mem _).mpr hgD)
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hEg0) ?_
  rw [eq_bot_iff]
  rintro M ⟨hM1, hM2⟩
  obtain ⟨r0, rfl⟩ := Ideal.mem_span_singleton'.mp hM1
  obtain ⟨s0, hs⟩ := Ideal.mem_span_singleton'.mp hM2
  set r : Matrix (Fin 2) (Fin 2) R_169 := show Matrix (Fin 2) (Fin 2) R_169 from r0
  set s : Matrix (Fin 2) (Fin 2) R_169 := show Matrix (Fin 2) (Fin 2) R_169 from s0
  rw [Submodule.mem_bot]
  change (r * Matrix.single 0 0 b : Matrix (Fin 2) (Fin 2) R_169) = 0
  have hs' : (s * Matrix.single 0 0 γ_R169 : Matrix (Fin 2) (Fin 2) R_169) =
      r * Matrix.single 0 0 b := hs
  ext i k
  fin_cases k
  · have hmem : (r * Matrix.single 0 0 b : Matrix (Fin 2) (Fin 2) R_169) i 0 ∈
        Ideal.span ({b} : Set R_169) ⊓ Ideal.span ({γ_R169} : Set R_169) := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_single_apply_same]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [← hs', Matrix.mul_single_apply_same]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [R_169.span_b_inf_span_γ 0, Submodule.mem_bot] at hmem
    simpa using hmem
  · simp [Matrix.mul_single_apply_of_ne]

/-- **`RING_000204` is not right CS**, by transposition. -/
@[dart_ring_property]
theorem not_P_110_right_R_204 : ¬ P_110.right R_204 := fun h =>
  not_P_110_left_R_204 ((MatrixTwoConn.left_iff_right (C := R_169) (n := Fin 2) P_110).mpr h)

end DartLean
