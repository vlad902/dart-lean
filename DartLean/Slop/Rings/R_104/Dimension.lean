module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.KrullDimTopOfOrderValuation
public import DartLean.Slop.Rings.R_104.WeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_104.LinearCoeff
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal

@[expose] public section

/-! # Dimensions of `R_104 = ∏_ℕ ℚ[[X, Y]]` -/

namespace DartLean

/-- **`#R_104 = 𝔠`** (DART `DIM_000003`): each factor `ℚ[[X, Y]]` has cardinality `𝔠`, and a
countably infinite product of those does too. -/
@[dart_ring_fact]
theorem R_104_card_eq : Cardinal.mk R_104 = Cardinal.continuum := by
  have h : Cardinal.mk (MvPowerSeries (Fin 2) ℚ) = Cardinal.continuum :=
    mk_arrow_eq_continuum (by simpa using Cardinal.aleph0_le_continuum)
  exact mk_arrow_eq_continuum h.le

/-- **`ringKrullDim R_104 = ⊤`** (`DIM_000001`): an infinite product of copies of `ℚ[[X, Y]]` has
infinite Krull dimension.  The coordinatewise `(X, Y)`-adic orders `v x n = ord (x n)` are
valuation-like (`MvPowerSeries.order_mul` over the domain `ℚ`), and `n ↦ X^(n^k)` has order
profile exactly `n ↦ n^k`, so the free-ultrafilter growth-rate primes of
`ringKrullDim_eq_top_of_orderValuation` form an infinite chain. -/
@[dart_ring_fact]
theorem R_104_krullDim_eq : ringClassicalKrullDim R_104 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine ringKrullDim_eq_top_of_orderValuation (R := R_104)
    (fun x n => MvPowerSeries.order ((x : ℕ → MvPowerSeries (Fin 2) ℚ) n))
    (fun n => MvPowerSeries.weightedOrder_one _)
    (fun n => MvPowerSeries.order_zero)
    (fun x y n => MvPowerSeries.order_mul _ _)
    (fun x y n => MvPowerSeries.min_order_le_add)
    fun k => ⟨fun n => (MvPowerSeries.X 0) ^ (n ^ k), fun n => ?_⟩
  change MvPowerSeries.order ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) ^ (n ^ k))
    = _
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]
  simp

/-- **`DIM_000005` for `RING_000104`: weak global dimension `2`.**  `≤ 2`: every finitely
generated ideal `I` of `∏ ℚ[[X, Y]]` has `pd (R/I) ≤ 2` (its syzygy module is a product of
uniformly-bounded free coordinate syzygy modules, hence projective), and the weak global dimension
is detected by f.g. ideals (`WeakGlobalDimFG.weakGlobalDim_le_of_fg_comm`).  `≥ 2`: the ideal
`(X, Y)` is not flat (`R_104.not_isFlat_XY`). -/
@[dart_ring_fact]
theorem R_104_weakGlobalDim_eq : weakGlobalDim R_104 = 2 :=
  le_antisymm R_104.weakGlobalDim_le_two R_104.two_le_weakGlobalDim

/-!
## `R_104 = ∏_ℕ ℚ[[X, Y]]`: `gl.dim = alephIndex 𝔠 + 3`

`x = (X)ᵢ` is a non-zero-divisor of `R_104`, `y = (Y)ᵢ` is a non-zero-divisor of `R_104 ⧸ (x)`, and
`(R_104 ⧸ (x)) ⧸ (y) ≅ ∏_ℕ ℚ` carries the Boolean family of coordinate indicators, a nice family of
size `𝔠` by Osofsky's Prop. 5 (B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer.
Math. Soc. 151 (1970) 641–649).  Theorem A there and Kaplansky's Theorem C (twice) give
`gl.dim R_104 ≥ alephIndex 𝔠 + 3`; Osofsky's upper bound (B. L. Osofsky, *Upper bounds on
homological dimensions*, Nagoya Math. J. 32 (1968) 315–322, Cor. 1.6) with `w.gl.dim R_104 = 2`
and `#R_104 = 𝔠` gives equality (`globalDimension_eq_of_quotient₂`).  So the value is `n + 3`
when `2^ℵ₀ = ℵₙ` and `∞` when `2^ℵ₀ ≥ ℵ_ω`.
-/

namespace R_104

open MvPowerSeries R_104 FlatChangeOfRings

theorem x_mem : cX 0 ∈ nonZeroDivisors R_104 :=
  mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ cX_mul_cancel 0 (by rw [ha, zero_mul])

/-- `Y` modulo `X`. -/
noncomputable abbrev yq : Bq (cX 0) := Ideal.Quotient.mk _ (cX 1)

/-- `X ∣ f Y ⟹ X ∣ f` in `ℚ[[X, Y]]`. -/
theorem X0_dvd_of_dvd_mul_X1 {f : S} (h : (X 0 : S) ∣ f * X 1) : (X 0 : S) ∣ f := by
  rw [X_dvd_iff] at h ⊢
  intro m hm
  have := h (m + Finsupp.single 1 1) (by simp [hm])
  rwa [X_def, coeff_add_mul_monomial, mul_one] at this

theorem yq_mem : yq ∈ nonZeroDivisors (Bq (cX 0)) := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨c, hc⟩ := ha
  choose d hd using fun i ↦ X0_dvd_of_dvd_mul_X1 (f := a i) ⟨c i, congrFun hc i⟩
  exact ⟨fun i ↦ d i, funext hd⟩

/-- Coordinate indicators. -/
noncomputable def ind (T : Set ℕ) : R_104 := by
  classical
  exact fun n ↦ if n ∈ T then 1 else 0

theorem ind_apply (T : Set ℕ) (n : ℕ) [Decidable (n ∈ T)] :
    ind T n = if n ∈ T then 1 else 0 := by
  unfold ind; congr

theorem ind_inter (S T : Set ℕ) : ind (S ∩ T) = ind S * ind T := by
  classical
  funext n
  change ind (S ∩ T) n = ind S n * ind T n
  rw [ind_apply, ind_apply, ind_apply]
  by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp [hS, hT]

theorem ind_empty : ind ∅ = 0 := by
  classical
  funext n
  change ind ∅ n = 0
  rw [ind_apply]
  simp

/-- The Boolean family in `(R_104 ⧸ (X)) ⧸ (Y)`. -/
noncomputable def e (T : Set ℕ) : Bq yq := Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (ind T))

theorem e_singleton_ne_zero (i : ℕ) : e {i} ≠ 0 := by
  classical
  intro h
  rw [e, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
  obtain ⟨c, hc⟩ := hb
  have h1 := congrArg constantCoeff (congrFun hc i)
  change constantCoeff (ind {i} i - cX 1 i * b i) = constantCoeff (cX 0 i * c i) at h1
  rw [ind_apply] at h1
  simp [cX] at h1

end R_104

open R_104 Cardinal in
/-- **`DIM_000004` (left) for `RING_000104`: `gl.dim (∏_ℕ ℚ[[X, Y]]) = alephIndex 𝔠 + 3`.** -/
@[dart_ring_fact]
theorem R_104_globalDimension_eq :
    globalDimension.{0} R_104 =
      ((alephIndexENat Cardinal.continuum.{0} + 3 : ℕ∞) : WithBot ℕ∞) := by
  have he := IsNiceFamily.of_boolean_uLift e (fun S T ↦ by simp only [e, ind_inter, map_mul])
    (by simp only [e, ind_empty, map_zero]) e_singleton_ne_zero
  rw [globalDimension_eq_of_quotient₂ x_mem yq_mem he R_104_weakGlobalDim_eq.le
    (R_104_card_eq.trans mk_uLift_set_nat.symm).le
    (aleph_one_le_continuum.trans_eq mk_uLift_set_nat.symm), mk_uLift_set_nat, add_assoc]
  rfl

end DartLean
