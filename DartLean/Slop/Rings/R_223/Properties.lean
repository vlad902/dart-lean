module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesSocle
public import DartLean.Slop.Rings.R_223.Entries -- shake: keep

@[expose] public section

/-! # `R_223 = R_222⟦X⟧`: ring-property facts

Short proofs of `P_m` facts about `R_223`.  The generic power-series facts (not subdirectly
irreducible, zero left socle) need only that `R_222` is nontrivial; the others are read off the
matrix units `E i j ∈ R_222` (`R_223/Entries.lean`).  The positive cells (directly irreducible,
nonsingular, semiregular, …) are not stated here: the closure transfers them from `R_222` along
`MP_14` (`RR_237`). -/

namespace DartLean

open PowerSeries R_223 R_222 EndFinsupp

namespace R_223.Props

theorem e_E0_mul (x : R_222) (j k l : ℕ) :
    e (E 0 j * x) k l = if k = 0 ∧ j ≤ l then e x j l else 0 := by
  rw [e_mul]
  by_cases hjl : j ≤ l
  · rw [Finset.sum_eq_single j (fun m _ hm => by rw [e_E (by omega)]; simp [hm])
      (by simp; omega), e_E (by omega)]
    by_cases hk : k = 0 <;> simp [hk, hjl]
  · rw [Finset.sum_eq_zero fun m hm => ?_]
    · simp [hjl]
    · rw [e_E (by omega)]
      simp only [Finset.mem_range] at hm
      simp [show m ≠ j by omega]

/-- `E₀₁ x E₀₁ = 0` for every `x ∈ R_222` (`x` is upper triangular, so `x₁₀ = 0`). -/
theorem E01_mul_mul_E01 (x : R_222) : E 0 1 * x * E 0 1 = 0 := by
  refine ext222 fun i j => ?_
  rw [e_mul, e_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [e_E0_mul, e_E (by omega)]
  split_ifs with h1 h2 <;> first | omega | simp

theorem e_E_mul (x : R_222) {i j : ℕ} (hij : i ≤ j) (k l : ℕ) :
    e (E i j * x) k l = if k = i ∧ j ≤ l then e x j l else 0 := by
  rw [e_mul]
  by_cases hjl : j ≤ l
  · rw [Finset.sum_eq_single j (fun m _ hm => by rw [e_E hij]; simp [hm])
      (by simp; omega), e_E hij]
    by_cases hk : k = i <;> simp [hk, hjl]
  · rw [Finset.sum_eq_zero fun m hm => ?_]
    · simp [hjl]
    · rw [e_E hij]
      simp only [Finset.mem_range] at hm
      simp [show m ≠ j by omega]

theorem e_mul_E (x : R_222) {i j : ℕ} (hij : i ≤ j) (k l : ℕ) :
    e (x * E i j) k l = if l = j then e x k i else 0 := by
  rw [e_mul]
  by_cases hl : l = j
  · subst hl
    rw [Finset.sum_eq_single i (fun m _ hm => by rw [e_E hij]; simp [hm])
      (by simp; omega), e_E hij]
    simp
  · rw [Finset.sum_eq_zero fun m _ => by rw [e_E hij]; simp [hl]]
    simp [hl]

/-- `r (1 - E₀₀) = 0` and `r E₀₁ = 0` force `r = 0`. -/
theorem ann_left (r : R_222) (h1 : r * (1 - E 0 0) = 0) (h2 : r * E 0 1 = 0) : r = 0 := by
  have hr : r = r * E 0 0 := by rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1
  refine ext222 fun k l => ?_
  rw [hr, e_mul_E _ le_rfl, e_zero]
  split_ifs
  · have := congrArg (fun y => e y k 1) h2
    simp only [e_mul_E _ (show 0 ≤ 1 by omega), e_zero] at this
    exact this
  · rfl

/-- `(1 - E₁₁) r = 0` and `E₀₁ r = 0` force `r = 0`. -/
theorem ann_right (r : R_222) (h1 : (1 - E 1 1) * r = 0) (h2 : E 0 1 * r = 0) : r = 0 := by
  have hr : r = E 1 1 * r := by rw [sub_mul, one_mul, sub_eq_zero] at h1; exact h1
  refine ext222 fun k l => ?_
  rw [hr, e_E_mul _ le_rfl, e_zero]
  split_ifs with h
  · have := congrArg (fun y => e y 0 l) h2
    simp only [e_E_mul _ (show 0 ≤ 1 by omega), h.2, and_self, ite_true, e_zero] at this
    exact this
  · rfl

/-- **Generic non-McCoy witness**: `f = E - u t`, `g = (1 - E) + u t` with `E u = u`, `u E = 0`
satisfy `f g = 0`; if no `r ≠ 0` kills `1 - E` and `u` on the left, `R` is not left McCoy. -/
theorem not_P_156_left_of_223 {A : Type*} [Ring A] {E u : A} (hE : IsIdempotentElem E)
    (h1 : E * u = u) (h2 : u * E = 0) (hu0 : u ≠ 0)
    (hann : ∀ r : A, r * (1 - E) = 0 → r * u = 0 → r = 0) : ¬ P_156.left A := by
  intro hmc
  have huu : u * u = 0 := by
    calc u * u = u * (E * u) := by rw [h1]
      _ = 0 := by rw [← mul_assoc, h2, zero_mul]
  have hE1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
  have hu1 : u * (1 - E) = u := by rw [mul_sub, mul_one, h2, sub_zero]
  set f : Polynomial A := Polynomial.C E - Polynomial.C u * Polynomial.X with hf
  set g : Polynomial A := Polynomial.C (1 - E) + Polynomial.C u * Polynomial.X with hg
  have hf0 : f ≠ 0 := fun h => hu0 (by
    simpa [f, Polynomial.coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hg0 : g ≠ 0 := fun h => hu0 (by
    simpa [g, Polynomial.coeff_one] using congrArg (fun p => p.coeff 1) h)
  have hfg : f * g = 0 := by
    have hX : ∀ a : A, Polynomial.X * Polynomial.C a = Polynomial.C a * Polynomial.X :=
      fun a => Polynomial.X_mul_C a
    have hXu : Polynomial.X * (Polynomial.C u * Polynomial.X) =
        Polynomial.C u * (Polynomial.X * Polynomial.X) := by rw [← mul_assoc, hX, mul_assoc]
    calc f * g = Polynomial.C (E * (1 - E)) + Polynomial.C (E * u - u * (1 - E)) * Polynomial.X
          - Polynomial.C (u * u) * Polynomial.X * Polynomial.X := by
          simp only [f, g, mul_add, sub_mul, Polynomial.C_mul, Polynomial.C_sub,
            mul_sub, mul_assoc, hX, hXu]
          abel
      _ = 0 := by rw [hE1, hu1, h1, huu, sub_self]; simp
  obtain ⟨r, hr, hrg⟩ := hmc f g hf0 hg0 hfg
  have c0 : r * (1 - E) = 0 := by
    simpa [g, Polynomial.coeff_one] using congrArg (fun p => p.coeff 0) hrg
  have c1 : r * u = 0 := by
    simpa [g, Polynomial.coeff_one] using congrArg (fun p => p.coeff 1) hrg
  exact hr (hann r c0 c1)

/-- The constant `a ∈ R_222` as an element of `R_223`. -/
noncomputable def C223 (a : R_222) : R_223 := C a

theorem coeff_mul_C_223 (t : R_223) (a : R_222) (n : ℕ) :
    coeff (R := R_222) n (t * C223 a) = coeff (R := R_222) n t * a :=
  PowerSeries.coeff_mul_C (R := R_222) _ _ _

theorem coeff_C_mul_223 (t : R_223) (a : R_222) (n : ℕ) :
    coeff (R := R_222) n (C223 a * t) = a * coeff (R := R_222) n t :=
  PowerSeries.coeff_C_mul (R := R_222) _ _ _

theorem C_sub_223 (a : R_222) : C223 (1 - a) = 1 - C223 a := by
  have : (C (1 - a) : R_222⟦X⟧) = 1 - C a := by rw [map_sub, map_one]
  exact this

theorem C_mul_223 (a b : R_222) : C223 a * C223 b = C223 (a * b) :=
  ((C : R_222 →+* R_222⟦X⟧).map_mul a b).symm

theorem coeff_C223 (a : R_222) (n : ℕ) :
    coeff (R := R_222) n (C223 a) = if n = 0 then a else 0 := coeff_C _ _

theorem C223_ne_zero {a : R_222} (h : a ≠ 0) : C223 a ≠ 0 := fun h0 => h (by
  simpa [coeff_C223] using congrArg (coeff (R := R_222) 0) h0)

end R_223.Props

open R_223.Props

section
/-- `PROP_000178` for `RING_000223`: the ideals `Xⁿ R_223` are nonzero with zero intersection. -/
@[dart_ring_property]
theorem not_P_178_R_223 : ¬ P_178 R_223 := SubdirectlyIrreducibleChain.not_P_178_powerSeries R_222

/-- `PROP_000100` for `RING_000223`, **left**: a power series ring has no minimal left ideal. -/
@[dart_ring_property]
theorem not_P_100_left_R_223 : ¬ P_100.left R_223 := fun h =>
  h (socle_powerSeries_eq_bot (R := R_222))

/-- `PROP_000011` for `RING_000223`: the constant `E₀₁` satisfies `E₀₁ t E₀₁ = 0` for all `t`. -/
@[dart_ring_property]
theorem not_P_11_R_223 : ¬ P_11 R_223 := by
  dsimp [P_11]
  intro h
  refine C223_ne_zero (E_ne_zero (i := 0) (j := 1) (by omega)) (h (C223 (E 0 1)) fun r => ?_)
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mul_C_223, coeff_C_mul_223, E01_mul_mul_E01]
  exact (map_zero _).symm

/-- `PROP_000156` for `RING_000223`, **left**: `f = E₀₀ - E₀₁ y`, `g = (1 - E₀₀) + E₀₁ y` have
`f g = 0`, but only `r = 0` kills `1 - E₀₀` and `E₀₁` on the left. -/
@[dart_ring_property]
theorem not_P_156_left_R_223 : ¬ P_156.left R_223 := by
  refine not_P_156_left_of_223 (E := C223 (E 0 0)) (u := C223 (E 0 1)) ?_ ?_ ?_
    (C223_ne_zero (E_ne_zero (by omega))) ?_
  · rw [IsIdempotentElem, C_mul_223, E_mul_E le_rfl le_rfl, ite_eq_left rfl]
  · rw [C_mul_223, E_mul_E le_rfl (by omega), ite_eq_left rfl]
  · rw [C_mul_223, E_mul_E (by omega) le_rfl, ite_eq_right (by omega)]
    exact map_zero _
  · intro r h1 h2
    refine PowerSeries.ext fun n => ?_
    rw [map_zero]
    refine ann_left _ ?_ ?_
    · have := congrArg (coeff (R := R_222) n) h1
      rwa [← C_sub_223, coeff_mul_C_223, map_zero] at this
    · have := congrArg (coeff (R := R_222) n) h2
      rwa [coeff_mul_C_223, map_zero] at this

/-- `PROP_000156` for `RING_000223`, **right**: in `R_223ᵐᵒᵖ` take `E = E₁₁`, `u = E₀₁`; only
`r = 0` has `(1 - E₁₁) r = 0 = E₀₁ r`. -/
@[dart_ring_property]
theorem not_P_156_right_R_223 : ¬ P_156.right R_223 := by
  refine not_P_156_left_of_223 (E := MulOpposite.op (C223 (E 1 1)))
    (u := MulOpposite.op (C223 (E 0 1))) ?_ ?_ ?_
    (by rw [Ne, MulOpposite.op_eq_zero_iff]; exact C223_ne_zero (E_ne_zero (by omega))) ?_
  · rw [IsIdempotentElem, ← MulOpposite.op_mul, C_mul_223, E_mul_E le_rfl le_rfl, ite_eq_left rfl]
  · rw [← MulOpposite.op_mul, C_mul_223, E_mul_E (by omega) le_rfl, ite_eq_left rfl]
  · rw [← MulOpposite.op_mul, C_mul_223, E_mul_E le_rfl (by omega), ite_eq_right (by omega),
      MulOpposite.op_eq_zero_iff]
    exact map_zero _
  · intro r h1 h2
    apply MulOpposite.unop_injective
    refine PowerSeries.ext fun n => ?_
    rw [MulOpposite.unop_zero, map_zero]
    refine ann_right _ ?_ ?_
    · have := congrArg (fun y => coeff (R := R_222) n (MulOpposite.unop y)) h1
      simp only [MulOpposite.unop_mul, MulOpposite.unop_sub, MulOpposite.unop_one,
        MulOpposite.unop_op, MulOpposite.unop_zero] at this
      rwa [← C_sub_223, coeff_C_mul_223, map_zero] at this
    · have := congrArg (fun y => coeff (R := R_222) n (MulOpposite.unop y)) h2
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] at this
      rwa [coeff_C_mul_223, map_zero] at this

end

end DartLean
