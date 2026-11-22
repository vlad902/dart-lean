module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.PowerSeries.TrivExtFamilySubsets
public import DartLean.Slop.Rings.R_115.DischingerMullerWeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000115` has cardinality `#L ^ ℵ₀`** (`DIM_000003`).  `R_115` is the trivial extension
of the skew power series ring `L((t))[[x; α]]` (as a set `ℕ → L((t))`) by `E = [x⁻¹]L((t))` (as a
set `ℕ →₀ L((t))`), and `#L((t)) = #L ^ ℵ₀`, which is unchanged by `(·) ^ ℵ₀` and by
`max ℵ₀ (·)`. -/
@[dart_ring_fact]
theorem R_115_card_eq (prm : R_115.Param.{u}) : Cardinal.mk (R_115 prm) = (#prm.L) ^ ℵ₀ := by
  set κ := (#prm.L) ^ ℵ₀ with hκ
  have hL : #(R_115.Coeffs prm) = κ := CardFam.mk_laurentSeries prm.L
  have hκ0 : ℵ₀ ≤ κ := CardFam.aleph0_le_power_aleph0 prm.L
  have hS : #(R_115.Series prm) = κ := by
    have e : R_115.Series prm ≃ (ℕ → R_115.Coeffs prm) :=
      ⟨LeftSkewPowerSeries.coeff, LeftSkewPowerSeries.ofCoeff, fun _ => rfl, fun _ => rfl⟩
    rw [e.cardinal_eq, CardFam.mk_nat_arrow, hL, hκ, ← power_mul, aleph0_mul_aleph0]
  have hC : #(R_115.Cogen prm) = κ := by
    have e : R_115.Cogen prm ≃ (ℕ →₀ R_115.Coeffs prm) :=
      ⟨SkewInversePoly.toFinsupp, SkewInversePoly.ofFinsupp, fun _ => rfl, fun _ => rfl⟩
    rw [e.cardinal_eq, CardFam.mk_finsupp_countable, hL, max_eq_right hκ0]
  change #(R_115.Series prm × R_115.Cogen prm) = κ
  rw [mk_prod, lift_id, lift_id, hS, hC, mul_eq_self hκ0]

namespace R_115

open LeftSkewPowerSeries TwoSidedIdeal

variable {K : Type*} [DivisionRing K] {α : K →+* K}

/-- The constant coefficient, as a ring hom `K[[x; α]] → K`. -/
def coeffZeroHom : LeftSkewPowerSeries K α →+* K where
  toFun f := f.coeff 0
  map_one' := by simp
  map_mul' f g := coeff_zero_mul f g
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_mul_X (g : LeftSkewPowerSeries K α) (n : ℕ) :
    (g * X).coeff n = if n = 0 then 0 else g.coeff (n - 1) := by
  rw [coeff_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [hn.ne', ↓reduceIte]
    rw [Finset.sum_eq_single (n - 1, 1)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have hj : j ≠ 1 := fun h => hne (by subst h; ext <;> simp; omega)
      simp [hj]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega)) h

theorem X_mul_eq (r : LeftSkewPowerSeries K α) :
    X * r = (⟨fun i => α (r.coeff i)⟩ : LeftSkewPowerSeries K α) * X := by
  ext n
  rw [coeff_mul_X, coeff_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [hn.ne', ↓reduceIte]
    rw [Finset.sum_eq_single (1, n - 1)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i ≠ 1 := fun h => hne (by subst h; ext <;> simp; omega)
      simp [hi]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega)) h

/-- A series vanishing below degree `m` is `g * xᵐ` with `g` its shift. -/
theorem eq_shift_mul_X_pow (m : ℕ) (f : LeftSkewPowerSeries K α) (h : ∀ i < m, f.coeff i = 0) :
    f = (⟨fun j => f.coeff (j + m)⟩ : LeftSkewPowerSeries K α) * X ^ m := by
  induction m generalizing f with
  | zero => ext n; simp
  | succ m ih =>
    have h1 : f = (⟨fun j => f.coeff (j + 1)⟩ : LeftSkewPowerSeries K α) * X := by
      ext n
      rw [coeff_mul_X]
      split_ifs with hn
      · subst hn; exact h 0 (by omega)
      · change f.coeff n = f.coeff (n - 1 + 1)
        congr 1; omega
    have h2 := ih (⟨fun j => f.coeff (j + 1)⟩ : LeftSkewPowerSeries K α)
      (fun i hi => h (i + 1) (by omega))
    rw [pow_succ, ← mul_assoc]
    conv_lhs => rw [h1, h2]
    have h3 : (⟨fun j => (⟨fun j => f.coeff (j + 1)⟩ : LeftSkewPowerSeries K α).coeff (j + m)⟩ :
        LeftSkewPowerSeries K α) = ⟨fun j => f.coeff (j + (m + 1))⟩ := by
      ext j
      change f.coeff (j + m + 1) = f.coeff (j + (m + 1))
      rw [add_assoc]
    rw [h3]

variable (hα : Function.Injective α)

/-- The maximal ideal `J = {f | f₀ = 0}` of `K[[x; α]]`. -/
def J : TwoSidedIdeal (LeftSkewPowerSeries K α) := (⊥ : TwoSidedIdeal K).comap coeffZeroHom

theorem mem_J {f : LeftSkewPowerSeries K α} : f ∈ J ↔ f.coeff 0 = 0 := by
  rw [J, mem_comap]; rfl

/-- A proper two-sided ideal lies in `J`: everything outside `J` is a unit. -/
theorem le_J_of_ne_top {Q : TwoSidedIdeal (LeftSkewPowerSeries K α)} (hQ : Q ≠ ⊤) : Q ≤ J := by
  intro f hf
  refine mem_J.mpr ?_
  by_contra h0
  obtain ⟨u, rfl⟩ := isUnit_iff_isUnit_coeff_zero.mpr (isUnit_iff_ne_zero.mpr h0)
  exact hQ ((one_mem_iff Q).mp (by simpa using Q.mul_mem_right _ (↑u⁻¹ : _) hf))

/-- In a prime containing `xᵐ`, also `x` lies: `x r x^k = α(r) x^{k+1}`. -/
theorem X_mem_of_X_pow_mem {P : TwoSidedIdeal (LeftSkewPowerSeries K α)} (hP : IsPrimeIdeal P) :
    ∀ m : ℕ, (X : LeftSkewPowerSeries K α) ^ m ∈ P → X ∈ P
  | 0, h => absurd ((one_mem_iff P).mp (by simpa using h)) hP.1
  | k + 1, h => by
    refine (hP.2 X (X ^ k) fun r => ?_).elim id (X_mem_of_X_pow_mem hP k)
    rw [X_mul_eq, mul_assoc, ← pow_succ']
    exact P.mul_mem_left _ _ h

/-- **Every nonzero prime of `K[[x; α]]` is `J`.**  A nonzero `f ∈ P` of order `m` is a unit
times `xᵐ`, so `xᵐ ∈ P`, hence `x ∈ P`, hence `J = K[[x; α]]·x ⊆ P`; and `P ⊆ J` because
everything outside `J` is a unit. -/
theorem eq_J_of_isPrimeIdeal {P : TwoSidedIdeal (LeftSkewPowerSeries K α)} (hP : IsPrimeIdeal P)
    (hb : P ≠ ⊥) : P = J := by
  have hunit : ∀ f : LeftSkewPowerSeries K α, f.coeff 0 ≠ 0 → IsUnit f := fun f hf =>
    isUnit_iff_isUnit_coeff_zero.mpr (isUnit_iff_ne_zero.mpr hf)
  refine le_antisymm (le_J_of_ne_top hP.1) (fun f hf => ?_)
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ P, g ≠ 0 := by
    by_contra! h
    exact hb (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  obtain ⟨m, hm, hm'⟩ := exists_order hg0
  have hfac := eq_shift_mul_X_pow m g hm'
  obtain ⟨u, hu⟩ := hunit (⟨fun j => g.coeff (j + m)⟩ : LeftSkewPowerSeries K α)
    (by simpa using hm)
  have hXm : (X : LeftSkewPowerSeries K α) ^ m ∈ P := by
    have := P.mul_mem_left (↑u⁻¹ : LeftSkewPowerSeries K α) g hg
    rwa [hfac, ← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
  have hX := X_mem_of_X_pow_mem hP m hXm
  rw [eq_shift_mul_X_pow 1 f (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact mem_J.mp hf), pow_one]
  exact P.mul_mem_left _ _ hX

include hα in
/-- **`K[[x; α]]` has classical Krull dimension `1`** (`K` a division ring, `α` injective): its
primes are exactly `0 ⊊ J`. -/
theorem ringClassicalKrullDim_eq_one : ringClassicalKrullDim (LeftSkewPowerSeries K α) = 1 := by
  have := noZeroDivisors (A := K) hα
  have hJ : IsPrimeIdeal (J : TwoSidedIdeal (LeftSkewPowerSeries K α)) :=
    isPrimeIdeal_comap_of_surjective _ (fun a => ⟨C a, by simp [coeffZeroHom]⟩)
      isPrimeIdeal_bot_of_isSimpleRing
  refine le_antisymm (ringClassicalKrullDim_le_one_of fun P Q hP hb hQ _ => ?_) ?_
  · rw [eq_J_of_isPrimeIdeal hP hb]
    exact le_J_of_ne_top hQ
  · have hbot : IsPrimeIdeal (⊥ : TwoSidedIdeal (LeftSkewPowerSeries K α)) := by
      refine ⟨bot_ne_top, fun a b hab => ?_⟩
      have h1 : a * 1 * b = 0 := hab 1
      rw [mul_one] at h1
      exact mul_eq_zero.mp h1
    refine one_le_ringClassicalKrullDim_of_lt hbot hJ (lt_of_le_of_ne bot_le fun h => ?_)
    have hXJ : (X : LeftSkewPowerSeries K α) ∈ J := mem_J.mpr (by simp)
    rw [← h] at hXJ
    have := congrArg (fun f : LeftSkewPowerSeries K α => f.coeff 1) (show X = 0 from hXJ)
    simp at this

end R_115

/-- **DART's `DIM_000001` for `RING_000115`: `1`.**  `R = T(S, E)` has the classical Krull
dimension of `S = K[[X; α]]` (`ringClassicalKrullDim_trivSqZeroExt`), whose primes are exactly
`0 ⊊ XS` (`R_115.ringClassicalKrullDim_eq_one`). -/
@[dart_ring_fact]
theorem R_115_krullDim_eq (prm : R_115.Param.{u}) :
    ringClassicalKrullDim (R_115 prm) = 1 := by
  change ringClassicalKrullDim (TrivSqZeroExt (R_115.Series prm) (R_115.Cogen prm)) = 1
  rw [ringClassicalKrullDim_trivSqZeroExt]
  exact R_115.ringClassicalKrullDim_eq_one (R_115.alpha_injective prm)

namespace R_115

variable (prm : R_115.Param.{u})

/-- `α(K)`. -/
noncomputable abbrev F : Subfield (R_115.Coeffs prm) := (R_115.alpha prm).fieldRange

/-- The paper's `U = ker β`, as an `α(K)`-subspace of `K`. -/
def kerBeta : Submodule (F prm) (R_115.Coeffs prm) where
  carrier := {k | R_115.beta prm k = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [AlphaSection.map_add, ha, hb, add_zero]
  zero_mem' := AlphaSection.map_zero _
  smul_mem' c k hk := by
    obtain ⟨c', hc'⟩ := RingHom.mem_fieldRange.mp c.property
    simp only [Set.mem_ofPred_eq] at hk ⊢
    rw [Algebra.smul_def, show algebraMap (F prm) (R_115.Coeffs prm) c = R_115.alpha prm c' from hc'.symm,
      mul_comm, AlphaSection.map_mul_alpha, hk, zero_mul]

instance : FiniteDimensional (F prm) (R_115.Coeffs prm) := by
  have h := R_115.P78.finiteDimensional_alpha_pow prm 1
  rw [pow_one] at h
  exact h

/-- An `α(K)`-basis of `ker β` (finite: `[K : α(K)] = n`). -/
noncomputable def basisU : Module.Basis (Fin (Module.finrank (F prm) (kerBeta prm))) (F prm) (kerBeta prm) :=
  Module.finBasis (F prm) (kerBeta prm)

theorem basis' : R_115.DMWeak.Basis' (R_115.beta prm) (fun i ↦ ((basisU prm i : kerBeta prm) :
    R_115.Coeffs prm)) where
  beta_alpha := R_115.beta_alpha prm
  beta_u i := (basisU prm i).property
  span k hk := by
    have hsum := (basisU prm).sum_repr ⟨k, hk⟩
    choose c hc using fun i ↦ RingHom.mem_fieldRange.mp ((basisU prm).repr ⟨k, hk⟩ i).property
    refine ⟨c, ?_⟩
    have := congrArg (fun x : kerBeta prm ↦ (x : R_115.Coeffs prm)) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, hc]
    rfl
  indep c hc := by
    have hli := (basisU prm).linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have h0 := hli (fun i ↦ ⟨R_115.alpha prm (c i), RingHom.mem_fieldRange_self _ _⟩) (by
      refine Subtype.ext ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def, Submodule.coe_zero]
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
      rfl)
    intro i
    have := congrArg Subtype.val (h0 i)
    exact R_115.alpha_injective prm (by simpa using this)

end R_115

/-- **DART's `DIM_000005` for `RING_000115`: `∞`.**  `R = S ⋉ E` with `E_S` generated by the
`X⁻ᵈ` subject to free relations; the second syzygy of `E^{(I)}` over `R` is `E^{(I × J')}`, and
`E^{(I)}` is never flat (`R_115.DMWeak.weakGlobalDim_eq_top`). -/
@[dart_ring_fact]
theorem R_115_weakGlobalDim_eq (prm : R_115.Param.{u}) : weakGlobalDim (R_115 prm) = ⊤ :=
  R_115.DMWeak.weakGlobalDim_eq_top (R_115.alpha_injective prm) (R_115.basis' prm)

/-- **DART's `DIM_000004` (left) for `RING_000115`: `∞`**, since `w.gl.dim ≤ l.gl.dim`. -/
@[dart_ring_fact]
theorem R_115_globalDimension_eq (prm : R_115.Param.{u}) : globalDimension.{u} (R_115 prm) = ⊤ :=
  top_le_iff.mp (R_115_weakGlobalDim_eq prm ▸ weakGlobalDim_le_globalDimension _)

/-- **DART's `DIM_000004` (right) for `RING_000115`: `∞`**, since `w.gl.dim ≤ r.gl.dim`. -/
@[dart_ring_fact]
theorem R_115_globalDimension_op_eq (prm : R_115.Param.{u}) :
    globalDimension.{u} (R_115 prm)ᵐᵒᵖ = ⊤ :=
  top_le_iff.mp (R_115_weakGlobalDim_eq prm ▸ weakGlobalDim_le_globalDimension_op _)

end DartLean
