module

public import DartLean.Slop.Rings.R_116.Properties
public import DartLean.Slop.Rings.R_116.Def
public import DartLean.Slop.Dimension.KrullDimFamilies
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_116.P_117
public import DartLean.Slop.RingTheorems.T_308
public import DartLean.Slop.RingTheorems.T_328
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

section

open MvPolynomial

/-! # `udim R_116 = 2`

`R_116 = ℚ[x, y, z]/(xz, yz)` is the union of the plane `z = 0` and the line `x = y = 0`.  The
ideals `(x)` (living on the plane) and `(z)` (living on the line) are uniform, independent, and
their sum is essential: `toPlane_116` has kernel `(z)`, and `x z = 0`. -/

namespace R_116

theorem toPlane_z : toPlane_116 z_116 = 0 := by
  simp [z_116, σ_116]

theorem toLine_z : toLine_116 z_116 = X 2 := by
  simp [z_116, τ_116]

theorem toPlane_x : toPlane_116 x_116 = X 0 := by
  simp [x_116, σ_116]

theorem mul_z_eq_zero {s : R_116} (hs : toLine_116 s = 0) : s * z_116 = 0 :=
  eq_zero_of_toPlane_toLine (by rw [map_mul, toPlane_z, mul_zero]) (by rw [map_mul, hs, zero_mul])

theorem mem_span_z {r : R_116} (hr : toPlane_116 r = 0) : r ∈ Ideal.span ({z_116} : Set R_116) := by
  obtain ⟨f, rfl⟩ := π_116_surjective r
  rw [toPlane_116_π] at hr
  have hf : f ∈ J_z := ker_σ_116 ▸ hr
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end R_116

end

/-- DART's `DIM_000003` (cardinality) for `RING_000116` (`ℚ[x,y,z]/(xz,yz)`): **`ℵ₀`**.
It is a countable (`R_116_countable`) and infinite (`R_116_infinite`) ring; cardinality is a
symmetric dimension, so the same value is recorded on both sides. -/
@[dart_ring_fact]
theorem R_116_card_eq : Cardinal.mk R_116 = Cardinal.aleph0 := by
  have : Countable R_116 := R_116_countable
  have : Infinite R_116 := R_116_infinite
  exact Cardinal.mk_eq_aleph0 R_116

namespace R_116

open MvPolynomial

theorem ringKrullDim_mvPoly_three : ringKrullDim (MvPolynomial (Fin 3) ℚ) = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- Killing one variable of `ℚ[x, y, z]` leaves dimension `≤ 2`. -/
theorem ringKrullDim_quotient_X_le (i : Fin 3) :
    ringKrullDim (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {(X i : MvPolynomial (Fin 3) ℚ)}) ≤ 2 := by
  refine withBot_le_two_of_add_one_le_three ?_
  rw [← ringKrullDim_mvPoly_three]
  exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero i))

/-- `R_116 ↠ ℚ[x, y]`, `z ↦ 0`. -/
noncomputable def toXY : R_116 →+* MvPolynomial (Fin 2) ℚ :=
  Ideal.Quotient.lift I_116
    ((aeval ![X 0, X 1, 0] : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) : _ →+* _)
    fun a ha => by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun c _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) ha
      rintro _ (rfl | rfl) <;> simp

theorem toXY_surjective : Function.Surjective toXY := by
  intro p
  refine ⟨Ideal.Quotient.mk I_116 (rename Fin.castSucc p), ?_⟩
  change (aeval ![X 0, X 1, 0] : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ)
    (rename Fin.castSucc p) = p
  have : (aeval ![X 0, X 1, 0] : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ).comp
      (rename Fin.castSucc) = AlgHom.id ℚ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ => φ p) this

theorem I_116_le_J_z : I_116 ≤ J_z := I_116_eq_inf ▸ inf_le_left

theorem I_116_le_J_xy : I_116 ≤ J_xy := I_116_eq_inf ▸ inf_le_right

/-- `R_116 / (z) ≅ ℚ[x,y,z]/(z)` has dimension `≤ 2`. -/
theorem ringKrullDim_quotient_z_le :
    ringKrullDim (R_116 ⧸ J_z.map (Ideal.Quotient.mk I_116)) ≤ 2 := by
  change ringKrullDim ((MvPolynomial (Fin 3) ℚ ⧸ I_116) ⧸ J_z.map (Ideal.Quotient.mk I_116)) ≤ 2
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I_116 J_z),
    sup_eq_right.mpr I_116_le_J_z]
  exact ringKrullDim_quotient_X_le 2

/-- `R_116 / (x, y) ≅ ℚ[x,y,z]/(x, y)`, a quotient of `ℚ[x,y,z]/(x)`, has dimension `≤ 2`. -/
theorem ringKrullDim_quotient_xy_le :
    ringKrullDim (R_116 ⧸ J_xy.map (Ideal.Quotient.mk I_116)) ≤ 2 := by
  change ringKrullDim ((MvPolynomial (Fin 3) ℚ ⧸ I_116) ⧸ J_xy.map (Ideal.Quotient.mk I_116)) ≤ 2
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I_116 J_xy),
    sup_eq_right.mpr I_116_le_J_xy]
  have hle : Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ)} ≤ J_xy :=
    Ideal.span_le.mpr (by
      simpa [J_xy] using (Ideal.subset_span (by simp) : (X 0 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.span {X 0, X 1}))
  exact (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle)).trans
    (ringKrullDim_quotient_X_le 0)

end R_116

/-- **`ringKrullDim R_116 = 2`** (`DIM_000001`): `ℚ[x,y,z]/(xz, yz)` is the plane `z = 0` glued
to the line `x = y = 0`.  Every prime contains `(z)` or `(x, y)` (their product is `0`), so
`dim R_116 ≤ max (dim ℚ[x,y,z]/(z)) (dim ℚ[x,y,z]/(x,y)) ≤ 2`
(`ringKrullDim_le_max_of_mul_eq_bot`); and `R_116 ↠ ℚ[x, y]` (`z ↦ 0`) gives `≥ 2`. -/
@[dart_ring_fact]
theorem R_116_krullDim_eq : ringClassicalKrullDim R_116 = 2 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine le_antisymm ?_ ?_
  · have hmul : J_z.map (Ideal.Quotient.mk I_116) * J_xy.map (Ideal.Quotient.mk I_116) = ⊥ := by
      rw [← Ideal.map_mul, eq_bot_iff]
      refine (Ideal.map_mono (Ideal.mul_le_inf.trans I_116_eq_inf.ge)).trans ?_
      rw [Ideal.map_quotient_self]
    exact (ringKrullDim_le_max_of_mul_eq_bot _ _ hmul).trans
      (max_le R_116.ringKrullDim_quotient_z_le R_116.ringKrullDim_quotient_xy_le)
  · have h := ringKrullDim_le_of_surjective _ R_116.toXY_surjective
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      at h
    simpa using h

/-- `R_116` is not regular: regular ⟹ Gorenstein ⟹ Cohen–Macaulay (`T_328`, `T_308`). -/
@[dart_ring_property]
theorem not_P_116_R_116 : ¬ P_116 R_116 := fun h => not_P_117_R_116 (T_308 (T_328 h))

/-- DART `DIM_000004` (left) for `RING_000116`: **`∞`**.  A commutative Noetherian ring that is
not regular has infinite global dimension (Serre). -/
@[dart_ring_fact]
theorem R_116_globalDimension_eq : globalDimension.{0} R_116 = ⊤ := by
  have : IsNoetherianRing R_116 := P_64_left_R_116
  exact globalDimension_eq_top_of_not_P_116 not_P_116_R_116

/-- DART `DIM_000005` for `RING_000116`: **`∞`** (Noetherian, so `w.gl.dim = gl.dim`). -/
@[dart_ring_fact]
theorem R_116_weakGlobalDim_eq : weakGlobalDim R_116 = ⊤ := by
  have : IsNoetherianRing R_116 := P_64_left_R_116
  exact weakGlobalDim_eq_top_of_not_P_116 not_P_116_R_116

section
open MvPolynomial
open R_116 in
/-- **DART's `DIM_000006` for `RING_000116`**: uniform dimension `2` (the ring is commutative, so
this is both cells). -/
@[dart_ring_fact]
theorem R_116_udim_eq : udim R_116 R_116 = 2 :=
  UDC.udim_eq_two_of_comm toPlane_116 (g := z_116) (z := x_116)
    (fun _ h => mem_span_z h)
    (UDC.isUniform_span_of_map toLine_116 (fun _ h => mul_z_eq_zero h)
      (by rw [toLine_z]; exact X_ne_zero _))
    x_116_mul_z_116 (by rw [toPlane_x]; exact X_ne_zero _)
end

end DartLean
