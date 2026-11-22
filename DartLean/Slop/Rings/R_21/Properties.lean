module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_21.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.OreExtension.SkewPolynomialPrimitive
public import DartLean.Slop.OreExtension.SkewPolynomialWeakAlgorithm

@[expose] public section

/-! # `R_21`: ring-property facts

Proofs of `P_m` facts about `R_21` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000021 = k[x; σ]` does not have stable range 1 (`PROP_000027`)

Degree lemma: `a = x`, `b = 1 + x²`, `x' = -x` satisfy `x' a + b = 1`, but `x + y (1 + x²)` has
positive degree for every `y` (degree is additive, so `deg (y b) ≥ 2 > 1`), hence is never a
unit (units of `k[x; σ]` have degree `0`). -/

namespace R_21

open _root_.SkewPolynomial

variable {D : Type*} [Ring D] [MulSemiringAction (Multiplicative ℕ) D] [NoZeroDivisors D]
  [Nontrivial D]

theorem not_isUnit_X_add (hφ : Function.Injective (φ : D →+* D)) (y : SkewPolynomial D) :
    ¬ IsUnit ((X : SkewPolynomial D) + y * (1 + X * X)) := by
  intro hu
  have h0 := DartLean.SkewPolynomial.natDegree_eq_zero_of_isUnit hφ hu
  have hX1 : DartLean.SkewPolynomial.natDegree (X : SkewPolynomial D) = 1 :=
    DartLean.SkewPolynomial.natDegree_X
  have hXX : DartLean.SkewPolynomial.natDegree (X * X : SkewPolynomial D) = 2 := by
    rw [DartLean.SkewPolynomial.natDegree_mul hφ X_ne_zero X_ne_zero, hX1]
  have hb : 2 ≤ DartLean.SkewPolynomial.natDegree (1 + X * X : SkewPolynomial D) := by
    have h := DartLean.SkewPolynomial.natDegree_sub_le (1 + X * X : SkewPolynomial D) 1
    rw [add_sub_cancel_left, hXX, DartLean.SkewPolynomial.natDegree_one] at h
    omega
  by_cases hy : y = 0
  · rw [hy, zero_mul, add_zero, hX1] at h0
    exact one_ne_zero h0
  · have hbne : (1 + X * X : SkewPolynomial D) ≠ 0 := by
      intro h
      rw [h, DartLean.SkewPolynomial.natDegree_zero] at hb
      omega
    have hmul := DartLean.SkewPolynomial.natDegree_mul hφ hy hbne
    have h := DartLean.SkewPolynomial.natDegree_sub_le
      ((X : SkewPolynomial D) + y * (1 + X * X)) X
    rw [add_sub_cancel_left, h0, hX1, hmul] at h
    simp at h
    omega

end R_21

/-- `PROP_000027` (stable range 1) fails for `RING_000021`. -/
@[dart_ring_property]
theorem not_P_27_R_21 (prm : R_21.Param.{u}) : ¬ P_27 (R_21 prm) := by
  have hφ : Function.Injective (SkewPolynomial.φ : prm.k →+* prm.k) := by
    rw [iterateAction_phi_eq]
    exact R_21.param_σ_injective prm
  refine StableRangeRefute.not_isStableRange1_of_witness (R := R_21 prm)
    (SkewPolynomial.X : SkewPolynomial prm.k) (1 + SkewPolynomial.X * SkewPolynomial.X)
    (-SkewPolynomial.X) (by noncomm_ring) fun y => ?_
  exact R_21.not_isUnit_X_add hφ y

end

section

/-! ## `R_21` is a left principal ideal domain (`PROP_000065`, on the left only)

DaRT records `PROP_000065` for `RING_000021` as `has_on_left = true` (reason: "Given in Lam FC p
21") and `has_on_right = false` (derived, since a right-PID domain would be right Noetherian,
contradicting `RING_000021`'s own defining "left-not-right Noetherian" property).  So only the
left cell is proved here, matching DaRT exactly — there is no discrepancy to report.

`R_21 prm = SkewPolynomial prm.k` is a domain (already an instance on `R_21`, `prm.k` being a
division ring and `prm.σ` injective), and a left principal ideal ring by
`SkewPolynomial.isPrincipalIdealRing_of_injective`, which needs `Function.Injective
(SkewPolynomial.φ : prm.k →+* prm.k)`.  Under the `r21Action prm := iterateAction prm.σ` instance
that gives `R_21 prm` its ring structure, `SkewPolynomial.φ = prm.σ`
(`DartLean.iterateAction_phi_eq`), so this reduces to `R_21.param_σ_injective`. -/

@[dart_ring_property]
theorem P_65_left_R_21 (prm : R_21.Param.{u}) : P_65.left (R_21 prm) := by
  dsimp only [P_65, RingProperty.left]
  refine ⟨inferInstance, ?_⟩
  have hφ : Function.Injective (SkewPolynomial.φ : prm.k →+* prm.k) := by
    rw [iterateAction_phi_eq]
    exact R_21.param_σ_injective prm
  exact SkewPolynomial.isPrincipalIdealRing_of_injective hφ

end

section

theorem R_21.phi_injective (prm : R_21.Param.{u}) :
    Function.Injective (SkewPolynomial.φ : prm.k →+* prm.k) := by
  rw [iterateAction_phi_eq]; exact R_21.param_σ_injective prm

theorem R_21.phi_not_surjective (prm : R_21.Param.{u}) :
    ¬ Function.Surjective (SkewPolynomial.φ : prm.k →+* prm.k) := by
  rw [iterateAction_phi_eq]; exact R_21.param_σ_not_surjective prm

/-- **`RING_000021` is left primitive (`PROP_000074`)**: `k` with `x` acting by `σ` is a faithful
simple left `k[x; σ]`-module; every nonzero ideal contains some `xᵈ`, which acts nontrivially
(`SkewPolynomial.P_74_left_of_injective`). -/
@[dart_ring_property]
theorem P_74_left_R_21 (prm : R_21.Param.{u}) : P_74.left (R_21 prm) :=
  SkewPolynomial.P_74_left_of_injective (R_21.phi_injective prm) (R_21.phi_not_surjective prm)

/-- **`RING_000021` is right primitive (`PROP_000074`)**: `k` with constants acting by right
multiplication and `x` by a shift `T(v σ(a)) = T(v) a`, `T(1) = 1` (a left inverse of
`σ : k_k → k_{σ(k)}`), is a faithful simple right module
(`SkewPolynomial.P_74_right_of_injective`). -/
@[dart_ring_property]
theorem P_74_right_R_21 (prm : R_21.Param.{u}) : P_74.right (R_21 prm) :=
  SkewPolynomial.P_74_right_of_injective (R_21.phi_injective prm) (R_21.phi_not_surjective prm)

end

section

/-- **`RING_000021` is a right free ideal ring (`PROP_000093`)**: the degree filtration of
`k[x; σ]` satisfies Cohn's right weak algorithm (top coefficients of a right-dependent family can
be cancelled because `σ^{d₀}(k) ⊆ σ^{dᵢ}(k)`), so every right ideal is free and `k[x; σ]` has IBN
(Cohn, *Free Ideal Rings and Localization in General Rings*, Thm. 2.4.6;
`SkewPolynomial.P_93_right_skew`). -/
@[dart_ring_property]
theorem P_93_right_R_21 (prm : R_21.Param.{u}) : P_93.right (R_21 prm) :=
  SkewPolynomial.P_93_right_skew (D := prm.k)

end

section

open _root_.SkewPolynomial

/-! ## `R_21 = k[x; σ]` is not a right Ore domain (`PROP_000094` on the right)

Mathlib's `OreSet S` is the *left* Ore condition (`S r ∩ R s ≠ ∅`), so `P_94.right R` asks for
common *right* multiples in `R`: `r R ∩ s R ∋` some `r·s' = s·r'` with `s'` regular.
Take `r = x`, `s = c·x` with `c ∉ σ(k)`.  The coefficients of `x·d` are `σ(dₘ)`, those of
`(cx)·n` are `c·σ(nₘ)`; equality at a nonzero coefficient `dₘ` would give
`c = σ(dₘ nₘ⁻¹)`.  So `xR ∩ cxR = 0`, and the Ore condition fails. -/

namespace SkewPolynomial

variable {D : Type*} [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D]

/-- If `c ∉ φ(D)`, then `Y·d = (cY)·n` forces `d = 0`. -/
theorem eq_zero_of_X_mul_eq_monomial_mul {c : D} (hc : ∀ e : D, (φ : D →+* D) e ≠ c)
    {d n : _root_.SkewPolynomial D} (h : monomial 1 1 * d = monomial 1 c * n) : d = 0 := by
  by_contra hd
  obtain ⟨m, hm⟩ := DartLean.SkewPolynomial.exists_coeff_ne_zero hd
  have hcoef := congrArg (fun p => coeff p (1 + m)) h
  simp only [DartLean.SkewPolynomial.coeff_monomial_mul_add, Function.iterate_one,
    one_mul] at hcoef
  have hn : coeff n m ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hcoef
    exact hm ((φ : D →+* D).injective (by rw [hcoef, map_zero]))
  refine hc (coeff d m * (coeff n m)⁻¹) ?_
  rw [map_mul, map_inv₀, hcoef, mul_assoc, mul_inv_cancel₀, mul_one]
  exact fun h0 => hn ((φ : D →+* D).injective (by rw [h0, map_zero]))

end SkewPolynomial

/-- **`PROP_000094` (Ore) fails for `RING_000021` on the right.** -/
@[dart_ring_property]
theorem not_P_94_right_R_21 (prm : R_21.Param.{u}) : ¬ P_94.right (R_21 prm) := by
  rintro ⟨inst⟩
  obtain ⟨c, hc⟩ : ∃ c : prm.k, ∀ e : prm.k, (SkewPolynomial.φ : prm.k →+* prm.k) e ≠ c := by
    by_contra hcon
    push Not at hcon
    refine R_21.param_σ_not_surjective prm fun c => ?_
    obtain ⟨e, he⟩ := hcon c
    rw [iterateAction_phi_eq] at he
    exact ⟨e, he⟩
  have hnz : ∀ z : R_21 prm, z ≠ 0 → MulOpposite.op z ∈ nonZeroDivisors (R_21 prm)ᵐᵒᵖ := by
    intro z hz
    exact mem_nonZeroDivisors_of_ne_zero (by simpa using hz)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc 0 (map_zero _)
  let Y : R_21 prm := (monomial 1 (1 : prm.k) : _root_.SkewPolynomial prm.k)
  let cY : R_21 prm := (monomial 1 c : _root_.SkewPolynomial prm.k)
  have hcX : cY ≠ 0 := by
    change monomial 1 c ≠ (0 : _root_.SkewPolynomial prm.k)
    rw [Ne, monomial_eq_zero_iff]; exact hc0
  have he := OreLocalization.ore_eq (S := nonZeroDivisors (R_21 prm)ᵐᵒᵖ)
    (MulOpposite.op Y) ⟨_, hnz _ hcX⟩
  set s' := OreLocalization.oreDenom (S := nonZeroDivisors (R_21 prm)ᵐᵒᵖ)
    (MulOpposite.op Y) ⟨_, hnz _ hcX⟩
  set n' := OreLocalization.oreNum (S := nonZeroDivisors (R_21 prm)ᵐᵒᵖ)
    (MulOpposite.op Y) ⟨_, hnz _ hcX⟩
  have he' : Y * (s' : (R_21 prm)ᵐᵒᵖ).unop = cY * n'.unop := congrArg MulOpposite.unop he
  have hd : (s' : (R_21 prm)ᵐᵒᵖ).unop = 0 :=
    SkewPolynomial.eq_zero_of_X_mul_eq_monomial_mul (D := prm.k) hc he'
  have : (s' : (R_21 prm)ᵐᵒᵖ) = 0 := by
    rw [← MulOpposite.op_unop (s' : (R_21 prm)ᵐᵒᵖ), hd]; rfl
  exact (nonZeroDivisors.coe_ne_zero s') this

end

end DartLean
