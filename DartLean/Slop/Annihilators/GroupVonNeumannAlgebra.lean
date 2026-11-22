module

public import DartLean.Slop.Annihilators.VonNeumannAWStar
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-! # The group von Neumann algebra of an ICC group is a II₁ factor

Source: J. T. Schwartz, *W\*-Algebras*, Gordon and Breach (1967), §5 pp. 162–167.

For a group `G` we let `L_g`, `R_g` be the left and right translation unitaries of
`ℓ²(G) = lp (fun _ : G ↦ ℂ) 2` and take `M := {R_g}'` (`rightCommutant G`), the commutant of the
right regular representation.  (By the commutation theorem `M` is the group von Neumann algebra
`{L_g}''`, but we never need this.)  With `δ = δ_1`:

* `τ x = ⟪δ, x δ⟫` is a trace on `M` (for `x ∈ M`, `(x δ_g)(h) = (x δ)(h g⁻¹)`, so
  `τ(xy) = ∑_g (xδ)(g⁻¹) (yδ)(g)` is symmetric), faithful (`x δ = 0 ⇒ x = 0`), hence `M` is
  finite (`isFiniteAWStar_rightCommutant`).
* If `G` is ICC, `M` is a factor: a central `z` has `zδ` constant on conjugacy classes, and an
  `ℓ²` function is zero on an infinite set where it is constant (`isFactor_rightCommutant`).
* If `G` has finite subgroups of unbounded order, then `p_F = |F|⁻¹ ∑_{a ∈ F} L_a` are non-zero
  projections with `τ p_F = |F|⁻¹`, so by `VNA.not_isAbelianProjection_of_trace` the factor `M`
  has no abelian projection.
-/

namespace DartLean.GroupVNA

open scoped lp ComplexOrder
open ContinuousLinearMap

variable {G : Type*}

section Reindex

/-- Reindexing `ℓ²(G)` along a bijection: `(reindex σ f) x = f (σ x)`. -/
noncomputable def reindexₗ (σ : G ≃ G) : ℓ²(G, ℂ) →ₗ[ℂ] ℓ²(G, ℂ) where
  toFun f := ⟨fun x => f (σ x), by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have hf := (memℓp_gen_iff hp).1 (lp.memℓp f)
    exact (memℓp_gen_iff hp).2
      ((σ.summable_iff (f := fun x => ‖f x‖ ^ (2 : ENNReal).toReal)).2 hf)⟩
  map_add' f g := by ext x; simp; rfl
  map_smul' c f := by ext x; simp

theorem reindexₗ_apply (σ : G ≃ G) (f : ℓ²(G, ℂ)) (x : G) : reindexₗ σ f x = f (σ x) := rfl

theorem inner_reindexₗ (σ : G ≃ G) (f g : ℓ²(G, ℂ)) :
    inner ℂ (reindexₗ σ f) (reindexₗ σ g) = inner ℂ f g := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact σ.tsum_eq (fun x => inner ℂ (f x) (g x))

/-- Reindexing as a bounded operator. -/
noncomputable def reindex (σ : G ≃ G) : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ) :=
  ((reindexₗ σ).isometryOfInner (inner_reindexₗ σ)).toContinuousLinearMap

@[simp]
theorem reindex_apply (σ : G ≃ G) (f : ℓ²(G, ℂ)) (x : G) : reindex σ f x = f (σ x) := rfl

theorem inner_reindex_left (σ : G ≃ G) (f g : ℓ²(G, ℂ)) :
    inner ℂ (reindex σ f) g = inner ℂ f (reindex σ.symm g) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← σ.symm.tsum_eq]
  simp

theorem star_reindex (σ : G ≃ G) : star (reindex σ) = reindex σ.symm := by
  rw [star_eq_adjoint, eq_comm, eq_adjoint_iff]
  intro f g
  rw [inner_reindex_left, Equiv.symm_symm]

theorem reindex_mul (σ τ : G ≃ G) : reindex σ * reindex τ = reindex (σ.trans τ) := by
  ext f x; rfl

theorem reindex_refl : reindex (Equiv.refl G) = 1 := by
  ext f x; rfl

end Reindex

section Translations

variable [Group G]

/-- Left translation `(L g f) x = f (g⁻¹ x)`. -/
noncomputable def L (g : G) : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ) := reindex (Equiv.mulLeft g⁻¹)

/-- Right translation `(R g f) x = f (x g)`. -/
noncomputable def R (g : G) : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ) := reindex (Equiv.mulRight g)

@[simp] theorem L_apply (g : G) (f : ℓ²(G, ℂ)) (x : G) : L g f x = f (g⁻¹ * x) := rfl

@[simp] theorem R_apply (g : G) (f : ℓ²(G, ℂ)) (x : G) : R g f x = f (x * g) := rfl

theorem L_commute_R (g h : G) : Commute (L g) (R h) := by
  ext f x; simp [mul_assoc]

theorem L_mul (g h : G) : L g * L h = L (g * h) := by
  ext f x; simp [mul_assoc]

theorem L_one : L (1 : G) = 1 := by
  ext f x; simp

theorem star_L (g : G) : star (L g) = L g⁻¹ := by
  rw [L, L, star_reindex]; congr 1; ext x; simp

theorem star_R (g : G) : star (R g) = R g⁻¹ := by
  rw [R, R, star_reindex]; congr 1; ext x; simp

open scoped Classical in
/-- The point mass `δ_g`. -/
noncomputable def δ (g : G) : ℓ²(G, ℂ) := lp.single 2 g 1

omit [Group G] in
open scoped Classical in
theorem δ_apply (g x : G) : δ g x = if x = g then 1 else 0 := by
  simp [δ, lp.single_apply, Pi.single_apply]

omit [Group G] in
theorem inner_δ_left (g : G) (f : ℓ²(G, ℂ)) : inner ℂ (δ g) f = f g := by
  classical
  simp [δ, lp.inner_single_left]

theorem L_δ (g h : G) : L g (δ h) = δ (g * h) := by
  ext x; simp only [L_apply, δ_apply]; split_ifs <;> simp_all [inv_mul_eq_iff_eq_mul]

theorem R_δ (g h : G) : R g (δ h) = δ (h * g⁻¹) := by
  ext x; simp only [R_apply, δ_apply]; split_ifs <;> simp_all [eq_mul_inv_iff_mul_eq]

variable (G) in
/-- `M = {R_g}'`, the commutant of the right regular representation. -/
noncomputable def rightCommutant : VonNeumannAlgebra ℓ²(G, ℂ) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (R (G := G)))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

theorem mem_rightCommutant_iff {x : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)} :
    x ∈ rightCommutant G ↔ ∀ g, Commute (R g) x := by
  change x ∈ StarSubalgebra.centralizer ℂ _ ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · rintro h g; exact (h _ ⟨g, rfl⟩).1
  · rintro h _ ⟨g, rfl⟩; exact ⟨h g, by rw [star_R]; exact h g⁻¹⟩

theorem L_mem (g : G) : L g ∈ rightCommutant G :=
  mem_rightCommutant_iff.2 fun h => (L_commute_R g h).symm

section Commutant

variable {x y : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)}

theorem apply_δ (hx : x ∈ rightCommutant G) (g : G) : x (δ g) = R g⁻¹ (x (δ 1)) := by
  have h1 : δ g = R g⁻¹ (δ 1) := by rw [R_δ, inv_inv, one_mul]
  rw [h1, ← mul_apply_eq_comp, ← (mem_rightCommutant_iff.1 hx g⁻¹).eq,
    mul_apply_eq_comp]

theorem apply_δ_apply (hx : x ∈ rightCommutant G) (g h : G) :
    x (δ g) h = x (δ 1) (h * g⁻¹) := by
  rw [apply_δ hx, R_apply]

/-- `δ = δ_1` is separating for `M`. -/
theorem eq_zero_of_apply_δ_one (hx : x ∈ rightCommutant G) (h0 : x (δ 1) = 0) : x = 0 := by
  classical
  have hg : ∀ g, x (δ g) = 0 := fun g => by rw [apply_δ hx, h0, map_zero]
  ext1 f
  have hs := (lp.hasSum_single (p := 2) (by norm_num) f).map x x.continuous
  have h' : ∀ i, x (lp.single 2 i (f i)) = 0 := by
    intro i
    have : lp.single 2 i (f i) = f i • δ i := by
      rw [δ, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, hg, smul_zero]
  simp only [Function.comp_def, h'] at hs
  rw [zero_apply]
  exact hs.unique hasSum_zero

theorem star_apply_δ_one (hx : x ∈ rightCommutant G) (g : G) :
    (star x) (δ 1) g = starRingEnd ℂ (x (δ 1) g⁻¹) := by
  rw [← inner_δ_left, star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm, inner_δ_left,
    apply_δ_apply hx, one_mul]

theorem inner_mul_δ (hx : x ∈ rightCommutant G) :
    inner ℂ (δ 1) ((x * y) (δ 1)) = ∑' g : G, x (δ 1) g⁻¹ * y (δ 1) g := by
  rw [mul_apply_eq_comp, ← adjoint_inner_left, ← star_eq_adjoint, lp.inner_eq_tsum]
  congr 1; ext g
  rw [star_apply_δ_one hx]
  simp [mul_comm]

theorem inner_mul_δ_comm (hx : x ∈ rightCommutant G) (hy : y ∈ rightCommutant G) :
    inner ℂ (δ 1) ((x * y) (δ 1)) = inner ℂ (δ 1) ((y * x) (δ 1)) := by
  rw [inner_mul_δ hx, inner_mul_δ hy, ← (Equiv.inv G).tsum_eq]
  congr 1; ext g
  simp [mul_comm]

end Commutant

end Translations

/-- An `ℓ²` function that is constant on an infinite set vanishes there. -/
theorem eq_zero_of_const_on_infinite (f : ℓ²(G, ℂ)) {S : Set G} (hS : S.Infinite) {c : ℂ}
    (h : ∀ s ∈ S, f s = c) : c = 0 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hsum := (memℓp_gen_iff hp).1 (lp.memℓp f)
  have ht := hsum.tendsto_cofinite_zero
  have : Infinite S := hS.to_subtype
  have ht' := ht.comp (Subtype.val_injective (p := (· ∈ S))).tendsto_cofinite
  have hconst : ((fun i => ‖f i‖ ^ (2 : ENNReal).toReal) ∘ (Subtype.val : S → G)) =
      fun _ => ‖c‖ ^ (2 : ENNReal).toReal := by
    ext s; simp [h s.val s.property]
  rw [hconst] at ht'
  have := tendsto_nhds_unique tendsto_const_nhds ht'
  rw [Real.rpow_eq_zero (norm_nonneg _) hp.ne'] at this
  exact norm_eq_zero.1 this

section Trace

variable [Group G]

/-- The trace `τ x = ⟪δ, x δ⟫` on `M = {R_g}'`. -/
noncomputable def trace : rightCommutant G →ₗ[ℂ] ℂ where
  toFun x := inner ℂ (δ (1 : G)) ((x : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) (δ 1))
  map_add' x y := by simp [inner_add_right]
  map_smul' c x := by simp [inner_smul_right]

theorem trace_apply (x : rightCommutant G) :
    trace x = inner ℂ (δ (1 : G)) ((x : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) (δ 1)) := rfl

theorem trace_mul_comm (x y : rightCommutant G) : trace (x * y) = trace (y * x) :=
  inner_mul_δ_comm x.property y.property

theorem trace_star_mul_self (x : rightCommutant G) :
    trace (star x * x) = (‖(x : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) (δ 1)‖ : ℂ) ^ 2 := by
  rw [trace_apply]
  change inner ℂ (δ 1) ((star (x : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) * x) (δ 1)) = _
  rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  rfl

theorem trace_one : trace (1 : rightCommutant G) = 1 := by
  rw [trace_apply]
  change inner ℂ (δ (1 : G)) (δ 1) = 1
  rw [inner_δ_left, δ_apply]; simp

theorem trace_proj {p : rightCommutant G} (hp : IsStarProjection p) :
    trace p = (‖(p : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) (δ 1)‖ : ℂ) ^ 2 := by
  calc trace p = trace (star p * p) := by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    _ = _ := trace_star_mul_self p

theorem trace_nonneg {p : rightCommutant G} (hp : IsStarProjection p) : 0 ≤ trace p := by
  rw [trace_proj hp, ← Complex.ofReal_pow]
  exact Complex.zero_le_real.2 (sq_nonneg _)

theorem eq_zero_of_trace_eq_zero {p : rightCommutant G} (hp : IsStarProjection p)
    (h : trace p = 0) : p = 0 := by
  rw [trace_proj hp, ← Complex.ofReal_pow, Complex.ofReal_eq_zero, sq_eq_zero_iff,
    norm_eq_zero] at h
  exact Subtype.ext (eq_zero_of_apply_δ_one p.property h)

/-- `M = {R_g}'` is finite: `x x* = f`, `x* x = 1` gives `τ(1 − f) = 0`. -/
theorem isFiniteAWStar_rightCommutant : IsFiniteAWStar (rightCommutant G) := by
  refine ⟨IsStarProjection.one _, fun f hf ⟨x, hx1, hx2⟩ _ => ?_⟩
  have h1 : trace f = trace (1 : rightCommutant G) := by rw [← hx1, trace_mul_comm, hx2]
  have h2 : trace (1 - f) = 0 := by rw [map_sub, h1, sub_self]
  exact (sub_eq_zero.1 (eq_zero_of_trace_eq_zero hf.one_sub h2)).symm

/-- ICC groups give factors (Schwartz p. 163). -/
theorem isFactor_rightCommutant
    (hICC : ∀ k : G, k ≠ 1 → (Set.range fun g : G => g⁻¹ * k * g).Infinite) :
    IsFactor (rightCommutant G) := by
  intro z hz
  set ζ := (z : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) (δ 1)
  have hLz : ∀ g, (z : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) * L g = L g * (z : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) :=
    fun g =>
    congrArg Subtype.val (hz ⟨L g, L_mem g⟩)
  have hconj : ∀ g k, ζ (g⁻¹ * k * g) = ζ k := by
    intro g k
    have e1 : (z : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) (δ g) = L g ζ := by
      rw [← mul_one g, ← L_δ, ← mul_apply_eq_comp, hLz, mul_one,
        mul_apply_eq_comp]
    have e2 := apply_δ_apply z.property g (k * g)
    rw [e1, L_apply, mul_inv_cancel_right] at e2
    rw [← mul_assoc] at e2
    exact e2
  have hsupp : ∀ k, k ≠ 1 → ζ k = 0 := fun k hk =>
    eq_zero_of_const_on_infinite ζ (hICC k hk) (by rintro _ ⟨g, rfl⟩; exact hconj g k)
  refine ⟨ζ 1, Subtype.ext ?_⟩
  have hmem : (z : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)) - algebraMap ℂ _ (ζ 1) ∈ rightCommutant G :=
    sub_mem z.property (algebraMap_mem _ _)
  have := eq_zero_of_apply_δ_one hmem (by
    ext k
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, δ_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hk
    · subst hk; simp [ζ]
    · simpa using hsupp k hk)
  exact sub_eq_zero.1 this

section Average

variable {F : Type*} [Group F] [Fintype F] (φ : F →* G)

/-- `∑_{a ∈ F} L_{φ a}`. -/
noncomputable def sumL : ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ) := ∑ a, L (φ a)

theorem sumL_mem : sumL φ ∈ rightCommutant G := sum_mem fun _ _ => L_mem _

theorem sumL_mul_sumL : sumL φ * sumL φ = (Fintype.card F : ℂ) • sumL φ := by
  rw [sumL, Finset.sum_mul]
  simp_rw [Finset.mul_sum, L_mul, ← map_mul]
  have : ∀ a : F, ∑ b, L (φ (a * b)) = ∑ c, L (φ c) := fun a =>
    Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun b => rfl)
  simp_rw [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]

theorem star_sumL : star (sumL φ) = sumL φ := by
  rw [sumL, star_eq_adjoint, map_sum]
  simp_rw [← star_eq_adjoint, star_L, ← map_inv]
  exact Fintype.sum_equiv (Equiv.inv F) _ _ (fun b => rfl)

theorem inner_sumL_δ (hφ : Function.Injective φ) :
    inner ℂ (δ (1 : G)) (sumL φ (δ 1)) = 1 := by
  classical
  simp_rw [sumL, sum_apply, inner_sum, L_δ, mul_one, inner_δ_left, δ_apply, eq_comm (a := (1 : G)),
    map_eq_one_iff φ hφ]
  simp

end Average

theorem exists_small_proj
    (hfin : ∀ n : ℕ, ∃ (F : Type) (_ : Group F) (_ : Fintype F) (φ : F →* G),
      Function.Injective φ ∧ n ≤ Fintype.card F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : rightCommutant G, IsStarProjection p ∧ p ≠ 0 ∧ (trace p).re < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  obtain ⟨F, _, _, φ, hφ, hcard⟩ := hfin n
  set c : ℂ := (Fintype.card F : ℂ)
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let p : rightCommutant G := ⟨c⁻¹ • sumL φ, SMulMemClass.smul_mem _ (sumL_mem φ)⟩
  have hp : IsStarProjection p := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change (c⁻¹ • sumL φ) * (c⁻¹ • sumL φ) = c⁻¹ • sumL φ
      rw [smul_mul_smul_comm, sumL_mul_sumL, smul_smul, mul_assoc, inv_mul_cancel₀ hc0,
        mul_one]
    · change star (c⁻¹ • sumL φ) = c⁻¹ • sumL φ
      rw [star_smul, star_sumL, star_inv₀]
      congr 1
      simp [c]
  have htr : trace p = c⁻¹ := by
    rw [trace_apply]
    change inner ℂ (δ (1 : G)) ((c⁻¹ • sumL φ) (δ 1)) = c⁻¹
    rw [smul_apply, inner_smul_right, inner_sumL_δ φ hφ, mul_one]
  refine ⟨p, hp, fun h0 => ?_, ?_⟩
  · have := htr; rw [h0, map_zero] at this; exact inv_ne_zero hc0 this.symm
  · rw [htr]
    have hcpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
    have : (c⁻¹).re = ((Fintype.card F : ℝ))⁻¹ := by
      simp [c, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    rw [this]
    have hn' : (ε⁻¹ : ℝ) < Fintype.card F := hn.trans_le (by exact_mod_cast hcard)
    calc ((Fintype.card F : ℝ))⁻¹ < (ε⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.2 hε) hn'
      _ = ε := inv_inv ε

/-- **Main theorem.**  For an ICC group with finite subgroups of unbounded order, `M = {R_g}'`
is a (nontrivial) AW\*-factor, finite, of type II (i.e. II₁). -/
theorem rightCommutant_typeII1
    (hICC : ∀ k : G, k ≠ 1 → (Set.range fun g : G => g⁻¹ * k * g).Infinite)
    (hfin : ∀ n : ℕ, ∃ (F : Type) (_ : Group F) (_ : Fintype F) (φ : F →* G),
      Function.Injective φ ∧ n ≤ Fintype.card F) :
    Nontrivial (rightCommutant G) ∧ IsAWStarAlgebra (rightCommutant G) ∧
      IsFactor (rightCommutant G) ∧ IsFiniteAWStar (rightCommutant G) ∧
      IsTypeII (rightCommutant G) := by
  have hF := isFactor_rightCommutant hICC
  have hfinite := isFiniteAWStar_rightCommutant (G := G)
  refine ⟨⟨⟨1, 0, fun h => ?_⟩⟩, VNA.isAWStarAlgebra _, hF, hfinite,
    (isTypeII_iff_of_isFiniteAWStar hfinite).2 ?_⟩
  · have := congrArg trace h
    rw [trace_one, map_zero] at this
    exact one_ne_zero this
  · exact VNA.not_isAbelianProjection_of_trace _ hF trace trace_mul_comm
      (fun p hp => trace_nonneg hp) (fun p hp h => eq_zero_of_trace_eq_zero hp h)
      (exists_small_proj hfin)

end Trace

end DartLean.GroupVNA

section

/-! # A II₁ factor in every universe (witness for `R_162.Param`)

J. T. Schwartz, *W\*-Algebras* (1967), §5 p. 165: the group of finitary permutations of an
infinite set is ICC, so its group von Neumann algebra is a factor of type II₁.

* `finitaryPerm α`: permutations of `α` moving finitely many points.
* `finitaryPerm_icc`: for `k ≠ 1` with `k a = b ≠ a`, the conjugates of `k` by the transpositions
  `(a c)`, `c ∉ {a, b}`, are pairwise distinct (each sends `c ↦ b`).
* `finitaryPerm_finite_subgroups`: `Perm (Fin n)` embeds (`extendDomainHom`).
* `exists_typeII1_factor`: in every universe `u` there is a nontrivial C\*-algebra satisfying
  Kaplansky's (A), (B), factor, finite and type II — namely `{R_g}'` on `ℓ²(finitaryPerm (ULift ℕ))`.
-/

namespace DartLean

open Equiv

/-- The finitary permutations of `α`. -/
def finitaryPerm (α : Type*) : Subgroup (Perm α) where
  carrier := {σ | {x | σ x ≠ x}.Finite}
  one_mem' := by simp
  mul_mem' {σ τ} hσ hτ := (hσ.union hτ).subset fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (by simp [Perm.mul_apply, h.1, h.2])
  inv_mem' {σ} hσ := by
    have : {x | σ⁻¹ x ≠ x} = {x | σ x ≠ x} := by
      ext x; simp only [Set.mem_ofPred_eq, ne_eq, Perm.inv_eq_iff_eq]; exact ne_comm
    change {x | σ⁻¹ x ≠ x}.Finite
    rw [this]; exact hσ

theorem swap_mem_finitaryPerm {α : Type*} [DecidableEq α] (a c : α) :
    swap a c ∈ finitaryPerm α :=
  (Set.toFinite {a, c}).subset fun x hx => by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hx (swap_apply_of_ne_of_ne h.1 h.2)

theorem finitaryPerm_icc {α : Type*} [Infinite α] (k : finitaryPerm α) (hk : k ≠ 1) :
    (Set.range fun g : finitaryPerm α => g⁻¹ * k * g).Infinite := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, (k : Perm α) a ≠ a := by
    by_contra! h
    exact hk (Subtype.ext (Perm.ext h))
  set b := (k : Perm α) a
  let D := {c : α // c ≠ a ∧ c ≠ b}
  have : Infinite D := by
    have : ({c | c ≠ a ∧ c ≠ b} : Set α) = ({a, b} : Set α)ᶜ := by
      ext c; simp
    have hinf : ({c | c ≠ a ∧ c ≠ b} : Set α).Infinite := by
      rw [this]; exact (Set.toFinite _).infinite_compl
    exact hinf.to_subtype
  let sw : D → finitaryPerm α := fun c => ⟨swap a c.val, swap_mem_finitaryPerm a c.val⟩
  have hconj : ∀ c : D, (((sw c)⁻¹ * k * sw c : finitaryPerm α) : Perm α) c.val = b := by
    intro c
    simp only [sw, Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, swap_inv,
      swap_apply_right]
    exact swap_apply_of_ne_of_ne ha (Ne.symm c.property.2)
  refine Set.infinite_of_injective_forall_mem (f := fun c : D => (sw c)⁻¹ * k * sw c)
    (fun c c' h => ?_) (fun c => ⟨sw c, rfl⟩)
  by_contra hcc
  have hne : c.val ≠ c'.val := fun h' => hcc (Subtype.ext h')
  have h1 := hconj c
  rw [show (sw c)⁻¹ * k * sw c = (sw c')⁻¹ * k * sw c' from h] at h1
  simp only [sw, Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, swap_inv,
    swap_apply_of_ne_of_ne c.property.1 hne] at h1
  have h2 : (k : Perm α) c.val = b := by
    have := congrArg (swap a c'.val) h1
    rwa [swap_apply_self, swap_apply_of_ne_of_ne ha (Ne.symm c'.property.2)] at this
  exact c.property.1 ((k : Perm α).injective h2)

theorem finitaryPerm_finite_subgroups {α : Type*} [Infinite α] (n : ℕ) :
    ∃ (F : Type) (_ : Group F) (_ : Fintype F) (φ : F →* finitaryPerm α),
      Function.Injective φ ∧ n ≤ Fintype.card F := by
  classical
  let e : Fin n ↪ α := Fin.valEmbedding.trans (Infinite.natEmbedding α)
  let f : Fin n ≃ {x : α // x ∈ Set.range e} := Equiv.ofInjective e e.injective
  let ψ := Perm.extendDomainHom f
  have hψ : ∀ σ, ψ σ ∈ finitaryPerm α := fun σ =>
    (Set.finite_range e).subset fun x hx => by
      by_contra h
      exact hx (Perm.extendDomain_apply_not_subtype σ f h)
  refine ⟨Perm (Fin n), inferInstance, inferInstance, ψ.codRestrict _ hψ, fun σ τ h => ?_, ?_⟩
  · exact Perm.extendDomainHom_injective f (congrArg Subtype.val h)
  · rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.self_le_factorial n

universe u

/-- A nontrivial AW\*-factor of type II₁ in every universe. -/
theorem exists_typeII1_factor :
    ∃ (S : Type u) (_ : CStarAlgebra S), Nontrivial S ∧ IsAWStarAlgebra S ∧ IsFactor S ∧
      IsFiniteAWStar S ∧ IsTypeII S :=
  ⟨GroupVNA.rightCommutant (finitaryPerm (ULift.{u} ℕ)), inferInstance,
    GroupVNA.rightCommutant_typeII1 (fun k hk => finitaryPerm_icc k hk)
      finitaryPerm_finite_subgroups⟩

end DartLean

end
