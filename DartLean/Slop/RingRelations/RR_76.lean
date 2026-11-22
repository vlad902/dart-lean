module

public import DartLean.Slop.RingRelations.RR_78
public import DartLean.Slop.Rings.R_82.Def

@[expose] public section

namespace DartLean

universe u

open EndFinsupp GoodearlBergman

namespace RR_76

variable (F : Type u) [Field F]

/-! ### `K = V ⊕ T` with `V ≅ ℕ →₀ F`, `t^{-(i+1)} ↔ eᵢ` -/

theorem finite_neg (x : K F) : {i : ℕ | x.coeff (-((i : ℤ) + 1)) ≠ 0}.Finite :=
  (Set.finite_Iio (-x.order).toNat).subset fun i hi => by
    have := HahnSeries.order_le_of_coeff_ne_zero hi
    simp only [Set.mem_Iio]
    omega

/-- The negative part of a Laurent series, as a vector of `ℕ →₀ F`. -/
noncomputable def π : K F →ₗ[F] (ℕ →₀ F) where
  toFun x := Finsupp.ofSupportFinite (fun i : ℕ => x.coeff (-((i : ℤ) + 1))) (finite_neg F x)
  map_add' x y := by ext i; simp [Finsupp.ofSupportFinite_coe, HahnSeries.coeff_add]
  map_smul' c x := by ext i; simp [Finsupp.ofSupportFinite_coe, HahnSeries.coeff_smul]

theorem π_apply (x : K F) (i : ℕ) : π F x i = x.coeff (-((i : ℤ) + 1)) := rfl

/-- `eᵢ ↦ t^{-(i+1)}`. -/
noncomputable def ι : (ℕ →₀ F) →ₗ[F] K F :=
  Finsupp.linearCombination F fun i : ℕ => HahnSeries.single (-((i : ℤ) + 1)) (1 : F)

theorem π_ι (v : ℕ →₀ F) : π F (ι F v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single j c =>
    ext i
    rw [π_apply, ι, Finsupp.linearCombination_single, HahnSeries.coeff_smul,
      HahnSeries.coeff_single, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right (Ne.symm h), smul_zero]

theorem ι_mem_V (v : ℕ →₀ F) : ι F v ∈ V F := by
  rw [ι, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact mem_V_iff.mpr fun k hk => HahnSeries.coeff_single_of_ne (by omega)

theorem ι_mem_Tge (N : ℕ) (w : ℕ →₀ F) (hw : ∀ i, N ≤ i → w i = 0) : ι F w ∈ Tge F (-N) := by
  rw [ι, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have hiN : i < N := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hi) (hw i (not_lt.mp h))
  exact Tge_antitone (by omega) (single_mem_Tge _)

theorem π_eq_zero {y : K F} (hy : y ∈ Tge F 0) : π F y = 0 := by
  ext i
  rw [π_apply]
  exact hy _ (by omega)

variable [CharZero F]

/-! ### The scalar part `ℚ + FM ↠ ℚ` -/

/-- `q·1 + f ↦ q`. -/
noncomputable def s : R_173 →+* ℚ :=
  (R_93.toQ : R_93 →+* ℚ).comp (Subalgebra.inclusion R_173Sub_le_R_93Sub).toRingHom

omit [Field F] [CharZero F] in
theorem s_spec (x : R_173) : x.val - algebraMap ℚ _ (s x) ∈ R_173FM := by
  obtain ⟨q, hq⟩ := x.property
  have : s x = q := R_93.scalarPart_eq (R_173FM_subset_R_58S hq)
  rw [this]; exact hq

/-- A matrix with finitely many nonzero entries has all its rows past some `N` equal to zero. -/
theorem bc_rows (f : Module.End ℚ (ℕ →₀ ℚ)) (hf : f ∈ R_173FM) :
    ∃ N : ℕ, ∀ (w : ℕ →₀ F) (i : ℕ), N ≤ i → RR_78.bcHom F f w i = 0 := by
  classical
  refine ⟨(hf.toFinset.biUnion fun j => (f (Finsupp.single j 1)).support).sup id + 1,
    fun w i hi => ?_⟩
  have hcol : ∀ j, f (Finsupp.single j 1) i = 0 := fun j => by
    by_contra h
    have hj : j ∈ hf.toFinset := (Set.Finite.mem_toFinset hf).mpr fun h0 => h (by rw [h0]; rfl)
    have : i ∈ hf.toFinset.biUnion fun j => (f (Finsupp.single j 1)).support :=
      Finset.mem_biUnion.mpr ⟨j, hj, Finsupp.mem_support_iff.mpr h⟩
    have := Finset.le_sup (f := id) this
    simp only [id] at this
    omega
  change RR_78.bc F f w i = 0
  rw [RR_78.bc, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [hcol j]

theorem bcHom_algebraMap (q : ℚ) :
    RR_78.bcHom F (algebraMap ℚ _ q) = algebraMap ℚ F q • (1 : Module.End F (ℕ →₀ F)) :=
  RR_78.ext_single F fun j => by
    change RR_78.bc F _ _ = _
    rw [RR_78.bc_single, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, RR_78.cast_smul, LinearMap.smul_apply, one_apply_eq_self,
      RR_78.cast_single, map_one]

/-! ### The embedding -/

/-- `x ↦ ι ∘ x ∘ π + s(x)·(1 - ι ∘ π)`: `x` acts on `V` as a column-finite matrix and on `T` as
its scalar part. -/
noncomputable def Θ (x : R_173) : E F :=
  ι F ∘ₗ RR_78.bcHom F x.val ∘ₗ π F + algebraMap ℚ F (s x) • (1 - ι F ∘ₗ π F)

theorem Θ_apply (x : R_173) (y : K F) :
    Θ F x y = ι F (RR_78.bcHom F x.val (π F y)) + algebraMap ℚ F (s x) • (y - ι F (π F y)) := rfl

/-- `Θ` as a ring hom. -/
noncomputable def ΘHom : R_173 →+* E F where
  toFun := Θ F
  map_one' := LinearMap.ext fun y => by
    rw [Θ_apply, show (1 : R_173).val = (1 : Module.End ℚ (ℕ →₀ ℚ)) from rfl, map_one, map_one,
      map_one, one_apply_eq_self, one_smul, one_apply_eq_self]
    abel
  map_mul' x y := LinearMap.ext fun z => by
    simp only [mul_apply_eq_comp, Θ_apply, map_mul, map_add, map_sub, map_smul, π_ι]
    simp only [sub_self, smul_zero, add_zero]
    rw [show (x * y : R_173).val = x.val * y.val from rfl, map_mul,
      mul_apply_eq_comp]
    module
  map_zero' := LinearMap.ext fun y => by
    rw [Θ_apply, show (0 : R_173).val = (0 : Module.End ℚ (ℕ →₀ ℚ)) from rfl, map_zero, map_zero]
    simp
  map_add' x y := LinearMap.ext fun z => by
    simp only [Θ_apply, map_add, LinearMap.add_apply]
    rw [show (x + y : R_173).val = x.val + y.val from rfl, map_add,
      LinearMap.add_apply, map_add]
    module

theorem ΘHom_apply (x : R_173) : ΘHom F x = Θ F x := rfl

theorem ΘHom_injective : Function.Injective (ΘHom F) := by
  intro x y h
  apply Subtype.val_injective
  apply RR_78.bcHom_injective F
  refine LinearMap.ext fun w => ?_
  have := congrArg (fun φ : E F => π F (φ (ι F w))) h
  simp only [ΘHom_apply, Θ_apply, π_ι, sub_self, smul_zero,
    add_zero] at this
  exact this

theorem ΘHom_mem (x : R_173) : ΘHom F x ∈ Rsub F := by
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, ?_⟩
  · rw [ΘHom_apply, Θ_apply]
    exact Submodule.add_mem _ (ι_mem_V F _)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ hy (ι_mem_V F _)))
  · rw [ΘHom_apply, Θ_apply, π_eq_zero F hy]
    simpa using Submodule.smul_mem _ _ hy
  · obtain ⟨N, hN⟩ := bc_rows F _ (s_spec x)
    have key : ∀ y : K F, Θ F x y - HahnSeries.C (algebraMap ℚ F (s x)) * y =
        ι F (RR_78.bcHom F (x.val - algebraMap ℚ _ (s x)) (π F y)) := fun y => by
      rw [Θ_apply, HahnSeries.C_mul_eq_smul, map_sub, bcHom_algebraMap, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
      module
    refine ⟨HahnSeries.C (algebraMap ℚ F (s x)), N + 1, by omega, fun y hy => ?_, fun y => ?_⟩
    · have hy0 : y ∈ Tge F 0 := Tge_antitone (by omega) hy
      rw [← sub_eq_zero]
      rw [ΘHom_apply, key, π_eq_zero F hy0, map_zero, map_zero]
    · rw [ΘHom_apply, key]
      exact Tge_antitone (by omega) (ι_mem_Tge F N _ fun i hi => hN _ i hi)

end RR_76

/-- `RINGRELATION_000076`: `RING_000173` (`ℚ + FM_ω(ℚ)`) `SUBRING_OF` `RING_000082` (Bergman's
non-unit-regular subring `R = R₁ ∩ R₂ ⊆ End_F(F((t)))` over a field `F` of characteristic zero).
Identify `V = span{t^{-(i+1)}}` with `ℕ →₀ F`; `q·1 + f` acts on `V` as the matrix `q·1 + f` and on
`T = F[[t]]` as `q` (`RR_76.ΘHom`). It preserves `V` and `T`, and differs from multiplication by
`q` by a map killing `T` with image in the finite-dimensional `span{t^{-1}, …, t^{-N}}`. -/
@[dart_ring_rel]
theorem RR_76 : ∀ prm : R_82.Param.{u}, SubringOf R_173 (R_82 prm) := by
  intro prm
  exact ⟨(RR_76.ΘHom (F_82 prm)).codRestrict (Rsub (F_82 prm)) (RR_76.ΘHom_mem _),
    fun _ _ h => RR_76.ΘHom_injective _ (congrArg Subtype.val h)⟩

end DartLean
