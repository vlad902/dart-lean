module

public import DartLean.Slop.Rings.R_153.P_154
public import DartLean.Slop.Rings.R_154.Properties
public import DartLean.RingProperties.P_70.Def
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-! # `RING_000153` has (left and right) global dimension `2`

* **`gl.dim ≥ 2`**: the left ideal `K = xS = {f : f₀ = 0}` is not projective.  For any
  `φ : K → R`, put `c = φ(x)`; from `x · (x d) = (x σ(d)) · x` we get
  `x φ(x d) = x σ(d) c`, so `φ(x d) = σ(d) c` (cancel `x` in the domain `S`), whose constant
  term `σ(d) c₀` must lie in `V₁` for **every** `d ∈ ℚ(i)`; hence `c₀ = 0`.  A dual basis would
  then write `x = ∑ φᵢ(x) pᵢ` with all `φᵢ(x), pᵢ ∈ K`, so `x ∈ K²`, which has no `x¹`-term.
* **`gl.dim ≤ 2`**: `R` is a left chain domain (`R_153.left_comparable`) and every left ideal
  `I ≠ 0` is countably generated: if `f ∈ I` has order `n`, every `y ∈ I` is
  `trunc_n(y) + c f` (`R_153.exists_mul_left`), and the degree-`≤ n` truncations form a countable
  set because `ℚ(i)` is countable.  `ChainCountable.globalDimension_le_two_of_chain` applies.
* The right side follows from the anti-automorphism `R_153 ≃+* R_153ᵐᵒᵖ`.
-/

namespace DartLean

open Complex SkewPowerSeries GaussDigits GaussApprox

namespace R_153

local notation "R" => { x // x ∈ R_153Sub }

/-- The constant coefficient `R → ℚ(i)`. -/
noncomputable def c0Hom : R →+* GaussRat :=
  SkewPowerSeries.constantCoeff.comp R_153Sub.subtype

theorem c0Hom_apply (f : R) : c0Hom f = (f : R_153Series).coeff 0 := rfl

/-- `K = xS`, the left ideal of series with constant term `0`. -/
noncomputable def K0 : Ideal R := RingHom.ker c0Hom

theorem mem_K0 {f : R} : f ∈ K0 ↔ (f : R_153Series).coeff 0 = 0 := RingHom.mem_ker

theorem coeff_one_mul_of_mem {a b : R_153Series} (ha : a.coeff 0 = 0) (hb : b.coeff 0 = 0) :
    (a * b).coeff 1 = 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [ha, hb]

theorem XC_mem (d : GaussRat) : (X * C d : R_153Series) ∈ R_153Sub := by
  rw [mem_R_153Sub, coeff_zero_mul]
  simp

/-- `x d ∈ K`. -/
noncomputable def yK (d : GaussRat) : K0 :=
  ⟨⟨X * C d, XC_mem d⟩, mem_K0.mpr (by simp)⟩

/-- `x ∈ K`. -/
noncomputable def xK : K0 := ⟨R_153X, mem_K0.mpr (by simp)⟩

/-- **Every functional `K → R` sends `x` into `K`.** -/
theorem map_xK_mem (φ : K0 →ₗ[R] R) : φ xK ∈ K0 := by
  set c := φ xK with hc
  -- `x · (x d) = (x σ d) · x`
  have hrel : ∀ d : GaussRat, (R_153X : R) • yK d = (yK (gaussConj d) : R) • xK := by
    intro d
    apply Subtype.ext; apply Subtype.ext
    change (X : R_153Series) * (X * C d) = (X * C (gaussConj d)) * X
    rw [mul_assoc, C_mul_X, gaussConj_gaussConj]
  have hval : ∀ d : GaussRat, ((φ (yK d) : R) : R_153Series) = C (gaussConj d) * (c : R_153Series) := by
    intro d
    have h := congrArg (fun y => ((y : R) : R_153Series)) (congrArg φ (hrel d))
    simp only [map_smul, smul_eq_mul, Subring.coe_mul] at h
    have h' : (X : R_153Series) * ((φ (yK d) : R) : R_153Series) =
        X * (C (gaussConj d) * (c : R_153Series)) := by
      rw [← mul_assoc]; exact h
    exact mul_left_cancel₀ X_ne_zero h'
  rw [mem_K0]
  by_contra hc0
  have hc0C : (((c : R_153Series).coeff 0 : GaussRat) : ℂ) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hpiG : piC ∈ GaussRat := ⟨piGauss, 1, one_ne_zero, by simp⟩
  have hmul : piC * (((c : R_153Series).coeff 0 : GaussRat) : ℂ) ≠ 0 :=
    mul_ne_zero piC_ne_zero hc0C
  let e : GaussRat := ⟨(piC * (((c : R_153Series).coeff 0 : GaussRat) : ℂ))⁻¹,
    inv_mem_GaussRat (GaussRat.mul_mem hpiG ((c : R_153Series).coeff 0).property) hmul⟩
  have hmem := (φ (yK (gaussConj e))).property
  rw [mem_R_153Sub, hval, coeff_zero_mul, gaussConj_gaussConj] at hmem
  simp only [coeff_C, ite_true, Subring.coe_mul] at hmem
  apply inv_piC_notMem_V₁
  convert hmem using 1
  change piC⁻¹ = (piC * _)⁻¹ * _
  field_simp

/-- **`K = xS` is not a projective left ideal**, so `R_153` is not left hereditary. -/
theorem not_projective_K0 : ¬ Module.Projective R K0 := by
  intro hP
  obtain ⟨s, hs⟩ := hP.out
  let L : R →+ GaussRat :=
    { toFun := fun y => (y : R_153Series).coeff 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h1 : L ((Finsupp.linearCombination R id (s xK) : K0) : R) = L (xK : R) := by
    rw [hs xK]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, map_sum] at h1
  have hzero : ∀ p ∈ (s xK).support, L ((((s xK) p • id p : K0)) : R) = 0 := by
    intro p _
    let φ : K0 →ₗ[R] R := Finsupp.lapply p ∘ₗ s
    have hφ : φ xK = s xK p := rfl
    have := map_xK_mem φ
    rw [hφ, mem_K0] at this
    exact coeff_one_mul_of_mem this (mem_K0.mp p.property)
  rw [Finset.sum_eq_zero hzero] at h1
  have : L (xK : R) = 1 := by simp [L, xK]
  exact zero_ne_one (h1.trans this)

/-- Truncation at degree `n` (stays in `R`: the constant term is unchanged). -/
noncomputable def trunc (n : ℕ) (y : R) : R :=
  ⟨ofCoeff fun k => if k ≤ n then (y : R_153Series).coeff k else 0, by
    simp only [mem_R_153Sub, Nat.zero_le, ↓reduceIte]; exact y.property⟩

theorem coeff_trunc (n : ℕ) (y : R) (k : ℕ) :
    ((trunc n y : R) : R_153Series).coeff k = if k ≤ n then (y : R_153Series).coeff k else 0 :=
  rfl

instance : Countable GaussRat := R_154.countable_GaussRat.to_subtype

theorem countable_range_trunc (n : ℕ) : (Set.range (trunc n)).Countable := by
  let Φ : (Fin (n + 1) → GaussRat) → R_153Series :=
    fun v => ofCoeff fun k => if h : k ≤ n then v ⟨k, by omega⟩ else 0
  have hΦ : (Set.range Φ).Countable := Set.countable_range Φ
  refine (hΦ.preimage Subtype.val_injective).mono ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨fun i => (y : R_153Series).coeff i, ?_⟩
  refine SkewPowerSeries.ext fun k => ?_
  simp only [Φ]
  rw [coeff_trunc]
  split_ifs <;> rfl

/-- **Every nonzero left ideal is countably generated**, with the generating sequence starting
at a chosen nonzero element. -/
theorem exists_gen (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ h : ℕ → R, (∀ n, h n ∈ I) ∧ h 0 ≠ 0 ∧ I ≤ Submodule.span R (Set.range h) := by
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hF : (f : R_153Series) ≠ 0 := fun h => hf0 (Subtype.ext h)
  obtain ⟨n, hn, hnlt⟩ := SkewPowerSeries.exists_ord hF
  -- `y - trunc_n y ∈ R f`
  have htail : ∀ y : R, ∃ c : R, c * f = y - trunc n y := by
    intro y
    refine R_153.exists_mul_left hn hnlt (fun q hq => ?_) ?_
    · change (y : R_153Series).coeff q - ((trunc n y : R) : R_153Series).coeff q = 0
      rw [coeff_trunc]; simp [show q ≤ n by omega]
    · have : ((y - trunc n y : R) : R_153Series).coeff n = 0 := by
        change (y : R_153Series).coeff n - ((trunc n y : R) : R_153Series).coeff n = 0
        rw [coeff_trunc]; simp
      rw [this]
      simp only [ZeroMemClass.coe_zero, zero_mul]
      rw [Function.iterate_fixed (by simp)]
      exact V₁.zero_mem
  have htrunc : ∀ y ∈ I, trunc n y ∈ I := by
    intro y hy
    obtain ⟨c, hc⟩ := htail y
    have : trunc n y = y - c * f := by rw [hc]; abel
    rw [this]
    exact I.sub_mem hy (I.smul_mem c hfI)
  set S : Set R := insert f (Set.range (trunc n) ∩ I) with hS
  have hSc : S.Countable := ((countable_range_trunc n).mono Set.inter_subset_left).insert f
  obtain ⟨e, he⟩ := hSc.exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨fun k => Nat.casesOn k f fun j => e j, ?_, hf0, ?_⟩
  · intro k
    cases k with
    | zero => exact hfI
    | succ j =>
      have : e j ∈ S := he ▸ Set.mem_range_self j
      rcases this with h | ⟨-, h⟩
      · exact h ▸ hfI
      · exact h
  · intro y hy
    obtain ⟨c, hc⟩ := htail y
    have hy' : y = trunc n y + c * f := by rw [hc]; abel
    rw [hy']
    refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.smul_mem _ c
      (Submodule.subset_span ⟨0, rfl⟩))
    have : trunc n y ∈ S := Or.inr ⟨⟨y, rfl⟩, htrunc y hy⟩
    rw [he] at this
    obtain ⟨j, hj⟩ := this
    exact ⟨j + 1, hj⟩

end R_153

open R_153 in
/-- `RING_000153` is **not left hereditary**. -/
@[dart_ring_property]
theorem not_P_70_left_R_153 : ¬ P_70.left R_153 := fun h => not_projective_K0 (h K0)

/-- `RING_000153` is **not right hereditary**. -/
@[dart_ring_property]
theorem not_P_70_right_R_153 : ¬ P_70.right R_153 := fun h =>
  not_P_70_left_R_153 (R_153.left_iff_right.mpr h)

end DartLean
