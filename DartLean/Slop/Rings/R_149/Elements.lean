module

public import DartLean.Slop.Rings.R_149.Def
public import DartLean.Slop.Socle.Socle
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

open MvPowerSeries

namespace DartLean

universe u

/-! # The structure of `R_149 = k[[x, y]]/(x², xy)`

Everything downstream rests on one computation, `mem_I_149_iff`: a power series lies in
`(x², xy)` exactly when all its monomials of `x`-degree `0` vanish and so does its coefficient of
`x`.  (The interesting inclusion writes `f = x²·A + xy·B`, with `A` collecting the coefficients
in `x`-degree `≥ 2` and `B` those in `x`-degree exactly `1`.)

So `R_149 = k[[y]] ⊕ k·x` as a `k`-module, with `x² = xy = 0`.  The consequences recorded here:
`x ≠ 0` and `x² = 0`, so `RING_000149` is not reduced; `r·x = ev(r)·x` for the residue map
`ev : R_149 → k`, so `(x) = k·x` is a minimal ideal, and it exhausts the socle
(`Subsets.lean`). -/

namespace R_149

/-- The exponent vector of `x`. -/
noncomputable def ex : Fin 2 →₀ ℕ := Finsupp.single 0 1

/-- The exponent vector of `y`. -/
noncomputable def ey : Fin 2 →₀ ℕ := Finsupp.single 1 1

/-- The exponent vector of `x²`. -/
noncomputable def ex2 : Fin 2 →₀ ℕ := Finsupp.single 0 2

@[simp] theorem ex_zero : ex 0 = 1 := Finsupp.single_eq_same
@[simp] theorem ex_one : ex 1 = 0 := Finsupp.single_eq_of_ne (by decide)
@[simp] theorem ey_zero : ey 0 = 0 := Finsupp.single_eq_of_ne (by decide)
@[simp] theorem ey_one : ey 1 = 1 := Finsupp.single_eq_same
@[simp] theorem ex2_zero : ex2 0 = 2 := Finsupp.single_eq_same
@[simp] theorem ex2_one : ex2 1 = 0 := Finsupp.single_eq_of_ne (by decide)

/-- The order on `Fin 2 →₀ ℕ` is coordinatewise, and there are only two coordinates. -/
theorem le_iff {m n : Fin 2 →₀ ℕ} : m ≤ n ↔ m 0 ≤ n 0 ∧ m 1 ≤ n 1 := by
  rw [Finsupp.le_def]
  refine ⟨fun h => ⟨h 0, h 1⟩, fun h i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

theorem X_zero_eq (prm : R_149.Param.{u}) : (X 0 : R_149Series prm) = monomial ex 1 := by
  conv_lhs => rw [← pow_one (X (0 : Fin 2) : R_149Series prm)]
  exact MvPowerSeries.X_pow_eq 0 1

theorem X_one_eq (prm : R_149.Param.{u}) : (X 1 : R_149Series prm) = monomial ey 1 := by
  conv_lhs => rw [← pow_one (X (1 : Fin 2) : R_149Series prm)]
  exact MvPowerSeries.X_pow_eq 1 1

theorem X_zero_sq_eq (prm : R_149.Param.{u}) : (X 0 ^ 2 : R_149Series prm) = monomial ex2 1 :=
  MvPowerSeries.X_pow_eq 0 2

theorem X_zero_mul_X_one_eq (prm : R_149.Param.{u}) :
    (X 0 * X 1 : R_149Series prm) = monomial (ex + ey) 1 := by
  rw [X_zero_eq, X_one_eq, monomial_mul_monomial, one_mul]

/-- The `x`-degree `≥ 2` part of `f`, divided by `x²`. -/
noncomputable def divSq (prm : R_149.Param.{u}) (f : R_149Series prm) : R_149Series prm :=
  fun m => coeff (m + ex2) f

@[simp] theorem coeff_divSq (prm : R_149.Param.{u}) (f : R_149Series prm) (m : Fin 2 →₀ ℕ) :
    coeff m (divSq prm f) = coeff (m + ex2) f := coeff_apply _ _

/-- The `x`-degree exactly `1` part of `f`, divided by `xy`. -/
noncomputable def divXY (prm : R_149.Param.{u}) (f : R_149Series prm) : R_149Series prm :=
  fun m => if m 0 = 0 then coeff (m + (ex + ey)) f else 0

@[simp] theorem coeff_divXY (prm : R_149.Param.{u}) (f : R_149Series prm) (m : Fin 2 →₀ ℕ) :
    coeff m (divXY prm f) = if m 0 = 0 then coeff (m + (ex + ey)) f else 0 := coeff_apply _ _

end R_149

open R_149

/-- **The defining ideal, coefficientwise.**  `f ∈ (x², xy)` iff every monomial of `f` of
`x`-degree `0` vanishes and so does the coefficient of `x`: the surviving monomials of
`k[[x,y]]/(x², xy)` are the `yʲ` and `x`. -/
theorem mem_I_149_iff (prm : R_149.Param.{u}) {f : R_149Series prm} :
    f ∈ I_149 prm ↔ (∀ m : Fin 2 →₀ ℕ, m 0 = 0 → coeff m f = 0) ∧ coeff ex f = 0 := by
  classical
  constructor
  · intro hf
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hf
    have key : ∀ m : Fin 2 →₀ ℕ, m 0 ≤ 1 → (m 0 = 0 ∨ m 1 = 0) → coeff m f = 0 := by
      intro m hm0 hm
      have h1 : ¬ (ex2 ≤ m) := by rw [le_iff]; simp only [ex2_zero, ex2_one]; omega
      have h2 : ¬ (ex + ey ≤ m) := by
        rw [le_iff]
        simp only [Finsupp.add_apply, ex_zero, ex_one, ey_zero, ey_one]
        omega
      rw [← hab, map_add, X_zero_sq_eq, X_zero_mul_X_one_eq, coeff_mul_monomial,
        coeff_mul_monomial, ite_eq_right h1, ite_eq_right h2, add_zero]
    exact ⟨fun m hm => key m (by omega) (Or.inl hm), key ex (by simp) (Or.inr (by simp))⟩
  · rintro ⟨h0, h1⟩
    refine Ideal.mem_span_pair.mpr ⟨divSq prm f, divXY prm f, ?_⟩
    ext m
    have hle1 : ex2 ≤ m ↔ 2 ≤ m 0 := by rw [le_iff]; simp
    have hle2 : ex + ey ≤ m ↔ (1 ≤ m 0 ∧ 1 ≤ m 1) := by rw [le_iff]; simp
    rw [map_add, X_zero_sq_eq, X_zero_mul_X_one_eq, coeff_mul_monomial, coeff_mul_monomial]
    rcases Nat.lt_or_ge (m 0) 2 with hm2 | hm2
    · have hn1 : ¬ (ex2 ≤ m) := fun h => by have := hle1.mp h; omega
      rcases Nat.eq_zero_or_pos (m 0) with hm0 | hm0
      · have hn2 : ¬ (ex + ey ≤ m) := fun h => by have := (hle2.mp h).1; omega
        rw [ite_eq_right hn1, zero_add, ite_eq_right hn2, h0 m hm0]
      · have hm01 : m 0 = 1 := by omega
        rcases Nat.eq_zero_or_pos (m 1) with hm1 | hm1
        · have hn2 : ¬ (ex + ey ≤ m) := fun h => by have := (hle2.mp h).2; omega
          have hmex : m = ex := by
            ext i; fin_cases i
            · simpa using hm01
            · simpa using hm1
          rw [ite_eq_right hn1, zero_add, ite_eq_right hn2, hmex, h1]
        · have hp2 : ex + ey ≤ m := hle2.mpr ⟨by omega, hm1⟩
          have hsub0 : (m - (ex + ey)) 0 = 0 := by
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, ex_zero, ey_zero]
            omega
          rw [ite_eq_right hn1, zero_add, ite_eq_left hp2, coeff_divXY, ite_eq_left hsub0,
            mul_one, tsub_add_cancel_of_le hp2]
    · have hp1 : ex2 ≤ m := hle1.mpr hm2
      rw [ite_eq_left hp1, coeff_divSq, mul_one, tsub_add_cancel_of_le hp1]
      rcases le_or_gt 1 (m 1) with hm1 | hm1
      · have hp2 : ex + ey ≤ m := hle2.mpr ⟨by omega, hm1⟩
        have hsubne : ¬ ((m - (ex + ey)) 0 = 0) := by
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, ex_zero, ey_zero]
          omega
        rw [ite_eq_left hp2, coeff_divXY, ite_eq_right hsubne, zero_mul, add_zero]
      · have hn2 : ¬ (ex + ey ≤ m) := fun h => by have := (hle2.mp h).2; omega
        rw [ite_eq_right hn2, add_zero]

/-! ### The elements `x` and `y`, and the residue map -/

/-- The residue map `R_149 → k`: the constant coefficient. -/
noncomputable def ev_149 (prm : R_149.Param.{u}) : R_149 prm →+* prm.k :=
  Ideal.Quotient.lift (I_149 prm) (constantCoeff : R_149Series prm →+* prm.k)
    fun _ ha => RingHom.mem_ker.mp (I_149_le_ker_constantCoeff prm ha)

@[simp] theorem ev_149_π (prm : R_149.Param.{u}) (f : R_149Series prm) :
    ev_149 prm (π_149 prm f) = constantCoeff f := rfl

/-- The class of `x` in `R_149`. -/
noncomputable def x_149 (prm : R_149.Param.{u}) : R_149 prm := π_149 prm (X 0)

/-- The class of `y` in `R_149`. -/
noncomputable def y_149 (prm : R_149.Param.{u}) : R_149 prm := π_149 prm (X 1)

theorem C_mul_X_zero_eq (prm : R_149.Param.{u}) (c : prm.k) :
    (C c * X 0 : R_149Series prm) = monomial ex c := by
  rw [← monomial_zero_eq_C_apply, X_zero_eq, monomial_mul_monomial, zero_add, mul_one]

theorem x_149_ne_zero (prm : R_149.Param.{u}) : x_149 prm ≠ 0 := by
  intro h
  rw [x_149, π_149_eq_zero_iff, mem_I_149_iff] at h
  have h2 := h.2
  rw [X_zero_eq, coeff_monomial_same] at h2
  exact one_ne_zero h2

theorem x_149_mul_self (prm : R_149.Param.{u}) : x_149 prm * x_149 prm = 0 := by
  rw [x_149, ← map_mul, π_149_eq_zero_iff, ← sq, I_149]
  exact Ideal.subset_span (Set.mem_insert _ _)

/-- `RING_000149` is **not reduced**: the class of `x` is nonzero and squares to zero. -/
theorem R_149_not_isReduced (prm : R_149.Param.{u}) : ¬ IsReduced (R_149 prm) := fun h =>
  x_149_ne_zero prm (h.eq_zero (x_149 prm) ⟨2, by rw [pow_two, x_149_mul_self]⟩)

/-- `R_149` is **local**: a quotient of the local ring `k[[x, y]]`. -/
instance (prm : R_149.Param.{u}) : IsLocalRing (R_149 prm) :=
  IsLocalRing.of_surjective' (π_149 prm) (π_149_surjective prm)

/-- `R_149` is **Noetherian**: a quotient of `k[[x, y]]`, Noetherian by the Hilbert basis theorem
for power series. -/
instance (prm : R_149.Param.{u}) : IsNoetherianRing (R_149 prm) :=
  isNoetherianRing_of_surjective (R_149Series prm) (R_149 prm) (π_149 prm) (π_149_surjective prm)

/-! ### `(x) = k·x` is a minimal ideal -/

/-- `x` kills the maximal ideal: `g·x ∈ (x², xy)` whenever `g` has zero constant term. -/
theorem mul_X_zero_mem_I_149 (prm : R_149.Param.{u}) {g : R_149Series prm}
    (hg : constantCoeff g = 0) :
    g * X 0 ∈ I_149 prm := by
  rw [X_zero_eq, mem_I_149_iff]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [coeff_mul_monomial, ite_eq_right]
    intro hle
    have := (le_iff.mp hle).1
    simp only [ex_zero] at this
    omega
  · rw [coeff_mul_monomial, ite_eq_left le_rfl, tsub_self, mul_one,
      coeff_zero_eq_constantCoeff_apply]
    exact hg

/-- **Every multiple of `x` is a scalar multiple of `x`**: `r·x = ev(r)·x`. -/
theorem mul_x_149 (prm : R_149.Param.{u}) (r : R_149 prm) :
    r * x_149 prm = π_149 prm (C (ev_149 prm r)) * x_149 prm := by
  obtain ⟨f, rfl⟩ := π_149_surjective prm r
  rw [x_149, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, π_149_eq_zero_iff, ev_149_π]
  have hrw : f * X 0 - C (constantCoeff f) * X 0 = (f - C (constantCoeff f)) * X 0 := by ring
  rw [hrw]
  exact mul_X_zero_mem_I_149 prm (by simp)

theorem C_mul_x_149_eq_zero_iff (prm : R_149.Param.{u}) {c : prm.k} :
    π_149 prm (C c) * x_149 prm = 0 ↔ c = 0 := by
  rw [x_149, ← map_mul, π_149_eq_zero_iff, C_mul_X_zero_eq, mem_I_149_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have h2 := h.2
    rwa [coeff_monomial_same] at h2
  · rintro rfl
    simp

theorem span_x_149_ne_bot (prm : R_149.Param.{u}) : Ideal.span {x_149 prm} ≠ ⊥ := by
  intro h
  exact x_149_ne_zero prm (by simpa [h] using Ideal.mem_span_singleton_self (x_149 prm))

/-- **`(x)` is a minimal ideal**: it is `k·x`, one-dimensional over `k`. -/
theorem isAtom_span_x_149 (prm : R_149.Param.{u}) : IsAtom (Ideal.span {x_149 prm}) := by
  refine ⟨span_x_149_ne_bot prm, fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ J, j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hJ0 (le_bot_iff.mp fun j hjJ => ?_)
    rw [Submodule.mem_bot]
    exact hcon j hjJ
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hJ.le hj)
  rw [mul_x_149] at hr
  have hc : ev_149 prm r ≠ 0 := by
    intro h0
    apply hj0
    rw [← hr, h0]
    exact (C_mul_x_149_eq_zero_iff prm).mpr rfl
  have hx : x_149 prm ∈ J := by
    have hmul : π_149 prm (C (ev_149 prm r)⁻¹) * j = x_149 prm := by
      rw [← hr, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc]
      simp
    exact hmul ▸ Ideal.mul_mem_left _ _ hj
  exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)) hJ.not_ge

/-! ### The socle -/

theorem y_149_mem_jacobson (prm : R_149.Param.{u}) :
    y_149 prm ∈ Ring.jacobson (R_149 prm) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (ev_149 prm (y_149 prm)) := hu.map (ev_149 prm)
  rw [y_149, ev_149_π, MvPowerSeries.constantCoeff_X] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

/-- **`soc(R_149) ≤ (x)`.**  The socle is killed by the Jacobson radical `(x, y)`, and `y·s = 0`
forces `s` to have no `yʲ` monomial, hence `s ∈ k·x`. -/
theorem socle_le_span_x_149 (prm : R_149.Param.{u}) :
    Ring.socle (R_149 prm) ≤ Ideal.span {x_149 prm} := by
  intro s hs
  have hy : y_149 prm * s = 0 := jacobson_mul_socle_eq_zero (y_149_mem_jacobson prm) hs
  obtain ⟨f, rfl⟩ := π_149_surjective prm s
  have hmem : (X 1 : R_149Series prm) * f ∈ I_149 prm := by
    rw [← π_149_eq_zero_iff, map_mul]
    exact hy
  obtain ⟨hz, -⟩ := (mem_I_149_iff prm).mp hmem
  have hA : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → coeff m f = 0 := by
    intro m hm
    have h := hz (ey + m) (by simp [hm])
    rwa [X_one_eq, coeff_add_monomial_mul, one_mul] at h
  have hI : f - C (coeff ex f) * X 0 ∈ I_149 prm := by
    rw [C_mul_X_zero_eq, mem_I_149_iff]
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [map_sub, hA m hm, coeff_monomial_ne, sub_zero]
      intro hme
      rw [hme] at hm
      simp at hm
    · rw [map_sub, coeff_monomial_same, sub_self]
  refine Ideal.mem_span_singleton'.mpr ⟨π_149 prm (C (coeff ex f)), ?_⟩
  rw [x_149, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub]
  exact (π_149_eq_zero_iff prm).mpr hI

end DartLean
