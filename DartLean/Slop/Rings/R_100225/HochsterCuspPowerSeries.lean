module

public import DartLean.Slop.Rings.R_100225.HochsterCuspGRing
public import DartLean.Slop.Rings.R_100225.HochsterCuspNoSqrt
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

open PowerSeries IsLocalRing AdicCompletion

open scoped TensorProduct

namespace DartLean

/-! # `R⟦T⟧` is not a G-ring (Nishimura (5.3), simplified)

Let `R` be Hochster's cusp ring, `B = R⟦T⟧`, `𝔪 = Q_0 + (T)` (`mB`) and `A = B_𝔪`.  Put
`ξ_j = X_j³ / X_j² ∈ A` for `j ≥ 1` (`X_j² ∉ 𝔪`); the partial sums `Σ_{1 ≤ j < n} ξ_j T^j` are
`𝔪`-adically Cauchy, so they converge to some `u ∈ Â` (`uu`), and `u² = c` (`uu_sq`) since
`ξ_j² = X_j²` and we are in characteristic `2`.  But `c` is not a square in `κ(0) = Frac A`
(`not_isSquare_kappa`, from `R_100225.not_map_eq_omega_mul`).  So over the degree-2 purely
inseparable extension `L = κ(0)(√c)` the formal fibre `L ⊗_A Â` contains the nonzero nilpotent
`√c ⊗ 1 - 1 ⊗ u` (`nilp`), and is not regular: `A` does not have geometrically regular formal
fibres, i.e. `B` is not a G-ring (`not_isGrothendieckRing_powerSeries`).

Nishimura instead passes to the finite `B`-algebra `B[W]/(W² + ω²)` and shows it is not even an
N-ring ((5.2.2), (5.3.2)); the geometric-regularity formulation of the formal fibres used here makes
that detour unnecessary. -/

namespace R_100225

/-- `B = R⟦T⟧`. -/
abbrev PB : Type := HRing⟦X⟧

/-- The maximal ideal `Q_0 + (T)` of `R⟦T⟧`. -/
noncomputable def mB : Ideal PB := (Q 0).comap (constantCoeff (R := HRing))

instance : mB.IsPrime := Ideal.comap_isPrime _ _

/-- `A = R⟦T⟧_𝔪`. -/
@[implicit_reducible]
noncomputable def AA : Type := Localization.AtPrime mB

noncomputable instance : CommRing AA := inferInstanceAs (CommRing (Localization.AtPrime mB))

noncomputable instance : Algebra PB AA := inferInstanceAs (Algebra PB (Localization.AtPrime mB))

instance : IsLocalization.AtPrime AA mB :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime mB) mB)

instance : IsLocalRing AA := IsLocalization.AtPrime.isLocalRing AA mB

theorem primeCompl_le : mB.primeCompl ≤ nonZeroDivisors PB :=
  le_nonZeroDivisors_of_noZeroDivisors fun h => (h : (0 : PB) ∉ mB) mB.zero_mem

instance : IsDomain AA := IsLocalization.isDomain_of_le_nonZeroDivisors AA primeCompl_le

theorem algebraMap_PB_AA_injective : Function.Injective (algebraMap PB AA) :=
  IsLocalization.injective _ primeCompl_le

/-- A ring hom `𝔽₂ → A`. -/
noncomputable def fromZMod : ZMod 2 →+* AA :=
  (algebraMap PB AA).comp (C.comp ((algebraMap Base HRing).comp (algebraMap (ZMod 2) Base)))

instance : CharP AA 2 := CharP.of_ringHom_of_ne_zero fromZMod 2 (by norm_num)

/-- `X_j³ ∈ R`. -/
noncomputable def cube (j : ℕ) : HRing := algebraMap Base HRing (xPow j 3 (by norm_num))

theorem cube_sq (j : ℕ) : cube j ^ 2 = sq j * sq j ^ 2 := by
  rw [cube, sq, ← map_pow, ← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext (by simp [← pow_add, ← pow_mul])

theorem C_sq_mem_primeCompl {j : ℕ} (hj : j ≠ 0) : (C (sq j) : PB) ∈ mB.primeCompl := by
  change C (sq j) ∉ mB
  rw [mB, Ideal.mem_comap, constantCoeff_C, sq, ← Ideal.mem_comap, comap_Q]
  exact xPow_notMem_P hj _

/-- `ξ_j = X_j³ / X_j² ∈ A` (and `0` for `j = 0`). -/
noncomputable def ξ (j : ℕ) : AA :=
  if hj : j = 0 then 0 else IsLocalization.mk' AA (C (cube j) : PB) ⟨_, C_sq_mem_primeCompl hj⟩

theorem ξ_sq {j : ℕ} (hj : j ≠ 0) : ξ j ^ 2 = algebraMap PB AA (C (sq j)) := by
  rw [ξ, dite_eq_right hj, ← IsLocalization.mk'_pow, IsLocalization.mk'_eq_iff_eq_mul]
  simp only [SubmonoidClass.mk_pow, ← map_pow, ← map_mul, cube_sq]

/-- The image of `T` in `A`. -/
noncomputable def TT : AA := algebraMap PB AA X

theorem TT_mem : TT ∈ maximalIdeal AA := by
  rw [TT, IsLocalization.AtPrime.to_map_mem_maximal_iff AA mB]
  change constantCoeff X ∈ Q 0
  rw [constantCoeff_X]
  exact (Q 0).zero_mem

/-- The partial sums `Σ_{1 ≤ j < n} ξ_j T^j`. -/
noncomputable def seq (n : ℕ) : AA := ∑ j ∈ Finset.Ico 1 n, ξ j * TT ^ j

theorem seq_succ_sub_mem (n : ℕ) : seq (n + 1) - seq n ∈ maximalIdeal AA ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [seq, seq, Finset.sum_Ico_succ_top hn, add_sub_cancel_left]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow TT_mem n)

/-- The `𝔪`-adic Cauchy sequence of partial sums. -/
noncomputable def seqCauchy : AdicCauchySequence (maximalIdeal AA) AA :=
  AdicCauchySequence.mk _ _ seq fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact neg_mem (seq_succ_sub_mem n)

/-- **`u = Σ_{j ≥ 1} ξ_j T^j ∈ Â`.** -/
noncomputable def uu : localCompletion AA := AdicCompletion.mk _ _ seqCauchy

/-- `c` in `A`. -/
noncomputable def cA : AA := algebraMap PB AA cc

theorem seq_sq (n : ℕ) : seq n ^ 2 = algebraMap PB AA (csum n) := by
  rw [seq, sum_pow_char, csum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [mul_pow, ξ_sq (by omega), map_mul, map_pow, TT, ← pow_mul, mul_comm j 2]

/-- **`u² = c` in `Â`.** -/
theorem uu_sq : uu ^ 2 = algebraMap AA (localCompletion AA) cA := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [map_pow, uu, AdicCompletion.evalₐ_mk, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of, ← map_pow,
    Ideal.Quotient.eq]
  change seq n ^ 2 - cA ∈ maximalIdeal AA ^ n
  rw [seq_sq, cA, ← map_sub, ← neg_sub, map_neg]
  refine neg_mem ?_
  obtain ⟨q, hq⟩ := X_pow_dvd_cc_sub_csum n
  rw [hq, map_mul, map_pow]
  refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega : n ≤ 2 * n) ?_)
  exact Ideal.pow_mem_pow TT_mem _

/-! ### `c` is not a square in `κ(0)` -/

/-- `κ(0) = Frac A`. -/
noncomputable abbrev κ : Type := (⊥ : Ideal AA).ResidueField

theorem not_sq_kappa (ℓ : κ) : ℓ ^ 2 ≠ algebraMap AA κ cA := by
  intro h
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AA) ℓ
  have hbK : algebraMap AA κ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have e1 : a ^ 2 = cA * b ^ 2 := by
    apply IsFractionRing.injective AA κ
    rw [map_pow, map_mul, map_pow, ← h, div_pow]
    field_simp
  obtain ⟨⟨α, σ⟩, hα⟩ := IsLocalization.mk'_surjective mB.primeCompl a
  change IsLocalization.mk' AA α σ = a at hα
  obtain ⟨⟨β, τ⟩, hβ⟩ := IsLocalization.mk'_surjective mB.primeCompl b
  change IsLocalization.mk' AA β τ = b at hβ
  have ha' : a * algebraMap PB AA σ = algebraMap PB AA α := by
    rw [← hα, IsLocalization.mk'_spec]
  have hb' : b * algebraMap PB AA τ = algebraMap PB AA β := by
    rw [← hβ, IsLocalization.mk'_spec]
  have e2 : (α * τ) ^ 2 = cc * (β * σ) ^ 2 := by
    apply algebraMap_PB_AA_injective
    simp only [map_pow, map_mul]
    rw [← ha', ← hb']
    change _ = cA * _
    linear_combination (algebraMap PB AA σ * algebraMap PB AA τ) ^ 2 * e1
  have e3 := congrArg (map ι) e2
  simp only [map_pow, map_mul, map_cc] at e3
  have e4 : map ι (α * τ) = ω * map ι (β * σ) := by
    have : (map ι (α * τ) - ω * map ι (β * σ)) ^ 2 = 0 := by
      rw [sub_pow_char, map_mul, map_mul, e3]
      ring
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [IsLocalization.mk'_zero] at hβ
    exact nonZeroDivisors.ne_zero hb hβ.symm
  have hσ0 : (σ : PB) ≠ 0 := fun h0 => σ.property (h0 ▸ mB.zero_mem)
  exact not_map_eq_omega_mul _ _ (mul_ne_zero hβ0 hσ0) e4

/-! ### The purely inseparable extension `L = κ(0)(√c)` -/

/-- `W² - c ∈ κ(0)[W]`. -/
noncomputable def poly : Polynomial κ := Polynomial.X ^ 2 - Polynomial.C (algebraMap AA κ cA)

theorem irreducible_poly : Irreducible poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [poly, Polynomial.natDegree_X_pow_sub_C]
    simp
  · intro x hx
    rw [Polynomial.IsRoot, poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hx
    exact not_sq_kappa x hx

instance : Fact (Irreducible poly) := ⟨irreducible_poly⟩

/-- `L = κ(0)(√c)`. -/
noncomputable abbrev LL : Type := AdjoinRoot poly

/-- The power basis `1, √c` of `L` over `κ(0)`. -/
noncomputable def pb : PowerBasis κ LL := AdjoinRoot.powerBasis irreducible_poly.ne_zero

instance : Module.Finite κ LL := pb.finite

instance : IsScalarTower AA κ LL := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem pb_dim : pb.dim = 2 := by
  rw [pb, AdjoinRoot.powerBasis_dim, poly, Polynomial.natDegree_X_pow_sub_C]

theorem root_sq : AdjoinRoot.root poly ^ 2 = algebraMap AA LL cA := by
  have := AdjoinRoot.eval₂_root poly
  rw [poly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at this
  rw [AdjoinRoot.algebraMap_eq' AA, RingHom.comp_apply]
  exact this

/-- The `√c`-coordinate `L → κ(0)`. -/
noncomputable def coordFun : LL →ₗ[κ] κ := pb.basis.coord ⟨1, by rw [pb_dim]; norm_num⟩

theorem coordFun_one : coordFun 1 = 0 := by
  have h0 : (pb.basis ⟨0, by rw [pb_dim]; norm_num⟩ : LL) = 1 := by
    rw [PowerBasis.coe_basis]; simp
  rw [coordFun, ← h0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff]

theorem coordFun_root : coordFun (AdjoinRoot.root poly) = 1 := by
  have h1 : (pb.basis ⟨1, by rw [pb_dim]; norm_num⟩ : LL) = AdjoinRoot.root poly := by
    rw [PowerBasis.coe_basis]
    simp [pb]
  rw [coordFun, ← h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

/-! ### The formal fibre over `(0)` along `L` is not reduced -/

instance : IsNoetherianRing AA := IsLocalization.isNoetherianRing mB.primeCompl _ inferInstance

instance : Nontrivial (localCompletion AA) := by
  have hinj := AdicCompletion.of_injective (maximalIdeal AA) AA
  exact ⟨⟨AdicCompletion.of _ _ 1, AdicCompletion.of _ _ 0, fun h => one_ne_zero (hinj h)⟩⟩

/-- `κ(0) ⊗_A Â`. -/
local notation "fW" => κ ⊗[AA] localCompletion AA

/-- `L ⊗_A Â`, the formal fibre over `(0)` base-changed to `L`. -/
local notation "fT" => LL ⊗[AA] localCompletion AA

instance : Nontrivial fW := by
  have hinj : Function.Injective ((Algebra.linearMap AA κ).rTensor (localCompletion AA)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective AA κ)
  have h0 : (1 : AA) ⊗ₜ[AA] (1 : localCompletion AA) ≠ 0 := by
    intro h'
    have := congrArg (TensorProduct.lid AA (localCompletion AA)) h'
    simp at this
  refine ⟨⟨1, 0, fun h => h0 (hinj ?_)⟩⟩
  rw [_root_.map_zero, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one,
    ← Algebra.TensorProduct.one_def]
  exact h

/-- **The nilpotent** `√c ⊗ 1 - 1 ⊗ u` of the formal fibre. -/
noncomputable def nilp : fT := AdjoinRoot.root poly ⊗ₜ[AA] 1 - 1 ⊗ₜ[AA] uu

theorem nilp_ne_zero : nilp ≠ 0 := by
  intro h
  have hmap := congrArg (LinearMap.rTensor (localCompletion AA)
    (LinearMap.restrictScalars AA coordFun)) h
  rw [nilp, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, _root_.map_zero] at hmap
  simp only [LinearMap.coe_restrictScalars, coordFun_one, coordFun_root,
    TensorProduct.zero_tmul, sub_zero] at hmap
  exact one_ne_zero (α := fW) (by rw [Algebra.TensorProduct.one_def]; exact hmap)

instance : Nontrivial fT := ⟨⟨nilp, 0, nilp_ne_zero⟩⟩

instance : CharP fT 2 := CharP.of_ringHom_of_ne_zero (algebraMap AA fT) 2 two_ne_zero

theorem nilp_sq : nilp ^ 2 = 0 := by
  rw [nilp, sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, one_pow, root_sq, uu_sq, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]

theorem not_isReduced_fT : ¬ IsReduced fT := fun h =>
  nilp_ne_zero (h.eq_zero _ ⟨2, nilp_sq⟩)

/-- **`R⟦T⟧` is not a G-ring** (Nishimura (5.3)): its local ring at `Q_0 + (T)` does not have
geometrically regular formal fibres. -/
theorem not_isGrothendieckRing_powerSeries : ¬ IsGrothendieckRing PB := by
  intro hG
  have h2 := HasGeometricallyRegularFormalFibers.of_ringEquiv'
    (IsLocalization.algEquiv mB.primeCompl (Localization.AtPrime mB) AA).toRingEquiv (hG.2 mB)
    ⊥ LL inferInstance
  have key : ((algebraMap κ LL).comp (algebraMap AA κ)).toAlgebra =
      (inferInstance : Algebra AA LL) :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [key] at h2
  exact not_isReduced_fT TauCeti.IsRegularRing.isReduced

/-- **`R⟦T⟧` lacks `PROP_000133`.** -/
theorem not_P_133_left_powerSeries : ¬ P_133.left PB := fun ⟨_, hG⟩ =>
  not_isGrothendieckRing_powerSeries hG

end R_100225

end DartLean
