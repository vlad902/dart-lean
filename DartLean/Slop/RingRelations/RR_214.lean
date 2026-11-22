module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_90.Def
public import DartLean.Slop.Rings.R_208.Def

@[expose] public section

namespace DartLean

namespace RR_214

/-- `R_90`'s second generator `y`. -/
noncomputable def y_90 : R_90 := π_90 (MvPolynomial.X 1)

theorem x_90_mul_y_90 : x_90 * y_90 = 0 := by
  rw [x_90, y_90, ← map_mul, π_90_eq_zero_iff, I_90]
  exact Ideal.subset_span (by simp)

/-- The constant part of the map `Poly208 1 → R_90`: `ℚ → R_90` via `π_90 ∘ MvPolynomial.C`. -/
noncomputable def cR90 : ℚ →+* R_90 := π_90.comp MvPolynomial.C

/-- `Polynomial ℚ → R_90`, sending the indeterminate to `x_90`. -/
noncomputable def φ0 : Polynomial ℚ →+* R_90 := Polynomial.eval₂RingHom cR90 x_90

theorem φ0_C (a : ℚ) : φ0 (Polynomial.C a) = π_90 (MvPolynomial.C a) := by
  rw [φ0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, cR90, RingHom.comp_apply]

theorem φ0_X : φ0 Polynomial.X = x_90 := by
  rw [φ0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- `Poly208 1 = ℚ[x][y] → R_90`, sending `x ↦ x_90` (through `φ0`) and `y ↦ y_90`. -/
noncomputable def ψ : Poly208 1 →+* R_90 := MvPolynomial.eval₂Hom φ0 (fun _ : Fin 1 => y_90)

theorem ψ_C (b : Polynomial ℚ) : ψ (MvPolynomial.C b) = φ0 b := MvPolynomial.eval₂Hom_C _ _ b

theorem ψ_X0 : ψ (MvPolynomial.X 0 : Poly208 1) = y_90 := MvPolynomial.eval₂Hom_X' _ _ _

theorem I_208_one_zero_mem_ker : x208 1 * MvPolynomial.X (0 : Fin 1) ∈ RingHom.ker ψ := by
  rw [RingHom.mem_ker, x208, map_mul, ψ_C, φ0_X, ψ_X0, x_90_mul_y_90]

theorem I_208_one_le_ker : I_208 1 ≤ RingHom.ker ψ := by
  rw [I_208, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exact I_208_one_zero_mem_ker

/-- The induced ring hom `Factor208 1 → R_90`. -/
noncomputable def toR90 : Factor208 1 →+* R_90 :=
  Ideal.Quotient.lift (I_208 1) ψ fun _ ha => RingHom.mem_ker.mp (I_208_one_le_ker ha)

/-- Every element of `R_90` (a two-generator `ℚ`-algebra) lifts along `ψ`. -/
theorem toEval_surj (f : MvPolynomial (Fin 2) ℚ) : ∃ p : Poly208 1, ψ p = π_90 f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C (Polynomial.C a), by rw [ψ_C, φ0_C]⟩
  | add p q hp hq =>
      obtain ⟨p', hp'⟩ := hp; obtain ⟨q', hq'⟩ := hq
      exact ⟨p' + q', by rw [map_add, hp', hq', map_add]⟩
  | mul_X p n hp =>
      obtain ⟨p', hp'⟩ := hp
      fin_cases n
      · exact ⟨p' * MvPolynomial.C Polynomial.X, by
          rw [map_mul, hp', ψ_C, φ0_X, map_mul]; rfl⟩
      · exact ⟨p' * MvPolynomial.X 0, by rw [map_mul, hp', ψ_X0, map_mul]; rfl⟩

theorem toR90_surjective : Function.Surjective toR90 := by
  intro r
  obtain ⟨f, rfl⟩ := π_90_surjective r
  obtain ⟨p, hp⟩ := toEval_surj f
  exact ⟨Ideal.Quotient.mk (I_208 1) p, by rw [toR90, Ideal.Quotient.lift_mk]; exact hp⟩

/-- `R_208 → Factor208 1`, evaluation at the `0`-th coordinate. -/
noncomputable def evalZero : R_208 →+* Factor208 1 := Pi.evalRingHom (fun n => Factor208 (n + 1)) 0

theorem evalZero_surjective : Function.Surjective evalZero := by
  intro y
  refine ⟨Function.update (0 : ∀ n, Factor208 (n + 1)) 0 y, ?_⟩
  change Function.update (0 : ∀ n, Factor208 (n + 1)) 0 y 0 = y
  exact Function.update_self (β := fun n => Factor208 (n + 1)) 0 y _

end RR_214

/-- `RINGRELATION_000214`: `RING_000090` (`ℚ[x,y]/(x²,xy)`) `IMAGE_OF` `RING_000208`
(noncoherent product `∏_{i≥1} R_i`), via evaluation at coordinate `0` (`R_208 ↠ R_1 = ℚ[x,y]/(xy)`,
DaRT's own indexing convention off by one from this repo's `Factor208`) followed by the further
quotient `ℚ[x,y]/(xy) ↠ ℚ[x,y]/(x²,xy) = R_90` killing `x²`. -/
@[dart_ring_rel]
theorem RR_214 : ImageOf R_90 R_208 :=
  ⟨RR_214.toR90.comp RR_214.evalZero,
    RR_214.toR90_surjective.comp RR_214.evalZero_surjective⟩

end DartLean
