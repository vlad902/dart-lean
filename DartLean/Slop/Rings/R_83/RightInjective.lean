module

public import DartLean.Slop.Rings.R_83.Corner
public import DartLean.Slop.Rings.R_83.TopRow
public import DartLean.Slop.EventuallyToeplitz.SterSZeroDivisors

@[expose] public section

namespace DartLean

universe u

attribute [-instance] Subring.toCommRing

/-! # `RING_000083`: the minimal right ideal `ε S` is injective

`ε = E₀₀(eₙ)`.  As a right `S`-module, `ε S` is the `F`-dual of the minimal left ideal `S ε`: a row
`(eₙ c₀, eₙ c₁, …)` is a sequence of `F`-functionals on `f₁V`, and every such sequence occurs
(`R_83.exists_cEnd_apply_eq`).  Baer's criterion for `ε S` then reduces to extending an `F`-linear
functional from the subspace `T ε ⊆ S` to all of `S`:

Given a right ideal `T` and a right-linear `h : T → ε S`, the functional
`Λ₀(u) = κ(h u)` (`ε (h u) ε = κ ε`) on `U = {u ∈ T | u ε = u}` extends to `Λ : S → F`, and the
row `m = (μ₀, μ₁, …)` with `μ_k z = Λ(E_{k0}(ρ(f₁ z))) v₀` satisfies `m b ε = Λ(b ε) ε` for every
`b`.  Hence `(h t − m t) b ε = 0` for all `b`, and primeness gives `h t = m t`
(`R_83.SterSMU.baer_eps`). -/

namespace R_83.SterSMU

open R_83 SterS Module LinearMap

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-! ### `S(C, F)` as an `F`-vector space -/

/-- `S(C, F)` as an `F`-vector space through the central scalars `D λ`. -/
@[instance_reducible]
noncomputable def moduleF (F F' : Type u) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] : Module F (SC F F') :=
  Module.compHom (SC F F') (Dhom F F')

attribute [local instance] moduleF

theorem smul_eq_D_mul (lam : F) (x : SC F F') : lam • x = D lam * x := rfl

theorem kappa_add (x y : SC F F') : kappa (x + y) = kappa x + kappa y := by
  change phiE F F' (cEnd (entry (x.val + y.val) 0 0) (vE F F')) = _
  rw [entry_add, map_add, LinearMap.add_apply, map_add]
  rfl

theorem kappa_D_mul (lam : F) (x : SC F F') : kappa (D lam * x) = lam * kappa x := by
  change phiE F F' (cEnd (entry (diag (algebraMap F (C F F') lam) * x.val) 0 0) (vE F F')) = _
  rw [DartLean.SterS.entry_diag_mul, cEnd_algebraMap_mul_apply, map_smul, smul_eq_mul]
  rfl

theorem kappa_mul_D (lam : F) (x : SC F F') : kappa (x * D lam) = lam * kappa x := by
  rw [← D_comm, kappa_D_mul]

/-! ### Row and column bookkeeping -/

theorem mu_add (c d : C F F') (i j : ℕ) : mu c i j + mu d i j = mu (c + d) i j :=
  Subtype.ext (muAt_add c d i j).symm

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → SC F F') :
    ((∑ k ∈ s, f k : SC F F') : E (C F F')) = ∑ k ∈ s, (f k : E (C F F')) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Subring.coe_add, ih]

/-- `x ε` is the column `∑ₖ E_{k0}(x_{k0} eₙ)`. -/
theorem mul_muAt_zero (x : E (C F F')) (c : C F F') :
    x * muAt c 0 0 = ∑ k ∈ (x (SterS.e 0)).support, muAt (entry x k 0 * c) k 0 := by
  classical
  refine LinearMap.ext fun v => Finsupp.ext fun i => ?_
  rw [mul_apply_eq_comp, muAt_apply, SterS.apply_single, LinearMap.sum_apply,
    Finsupp.finsetSum_apply]
  simp only [muAt_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rw [mul_assoc]
  · rw [entry_def, Finsupp.notMem_support_iff.mp hi, zero_mul]

theorem mul_eps (b : SC F F') :
    b * eps F F' = ∑ k ∈ (b.val (SterS.e 0)).support, mu (entry b.val k 0 * eLastC) k 0 := by
  apply Subtype.ext
  rw [coe_sum]
  exact mul_muAt_zero b.val eLastC

/-- The row `(μ₀, μ₁, …)` times a matrix unit. -/
theorem topRow'_mul_muAt (μ : ℕ → C F F') (c : C F F') (k l : ℕ) :
    DartLean.SterS.rowMat' μ * muAt c k l = muAt (μ k * c) 0 l := by
  refine LinearMap.ext fun v => Finsupp.ext fun i => ?_
  rw [mul_apply_eq_comp, muAt_apply, SterS.apply_single, DartLean.SterS.entry_rowMat', muAt_apply,
    Finsupp.single_apply]
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc]
  · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), zero_mul]

/-! ### The functionals `ψ_k` and the row `μ` -/

theorem rk1_add (φ : Module.Dual F (V F')) (u u' : V F') :
    rk1 φ (u + u') = rk1 φ u + rk1 φ u' := by
  refine cEnd_injective (LinearMap.ext fun z => ?_)
  rw [map_add, LinearMap.add_apply]
  change DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (φ (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') z) • (u + u')) =
    DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (φ (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') z) • u) +
      DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (φ (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') z) • u')
  rw [smul_add, map_add]

theorem rk1_smul (φ : Module.Dual F (V F')) (lam : F) (u : V F') :
    rk1 φ (lam • u) = algebraMap F (C F F') lam * rk1 φ u := by
  refine cEnd_injective (LinearMap.ext fun z => ?_)
  rw [cEnd_algebraMap_mul_apply]
  change DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (φ (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') z) • (lam • u)) =
    lam • DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (φ (DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') z) • u)
  rw [smul_comm, map_smul]

theorem rk1_phiE_cEnd_vE (c : C F F') : rk1 (phiE F F') (cEnd c (vE F F')) = c * eLastC := by
  refine cEnd_injective (LinearMap.ext fun z => ?_)
  rw [cEnd_rk1_apply _ _ (f1S_cEnd_apply c _), phiE_f1S, cEnd_mul, cEnd_eLastC,
    mul_apply_eq_comp, eLast_apply, map_smul]

/-- `ψ_k(z) = Λ(E_{k0}(ρ z))`, `ρ z = rk1 φ₀ z`. -/
noncomputable def psi (Λ : SC F F' →ₗ[F] F) (k : ℕ) : Module.Dual F (V F') where
  toFun z := Λ (mu (rk1 (phiE F F') z) k 0)
  map_add' z z' := by rw [rk1_add, ← mu_add, map_add]
  map_smul' lam z := by
    rw [rk1_smul, ← D_mul_mu, ← smul_eq_D_mul, map_smul]
    rfl

/-- `μ_k = v₀ ⊗ ψ_k ∈ C`. -/
noncomputable def muRow (Λ : SC F F' →ₗ[F] F) (k : ℕ) : C F F' := rk1 (psi Λ k) (vE F F')

theorem muRow_mul (Λ : SC F F' →ₗ[F] F) (k : ℕ) (c : C F F') :
    muRow Λ k * (c * eLastC) =
      algebraMap F (C F F') (Λ (mu (c * eLastC) k 0)) * eLastC := by
  refine cEnd_injective (LinearMap.ext fun z => ?_)
  rw [cEnd_algebraMap_mul_apply, cEnd_mul, cEnd_mul, cEnd_eLastC, mul_apply_eq_comp,
    mul_apply_eq_comp, muRow, cEnd_rk1_apply _ _ f1S_vE, eLast_apply, map_smul]
  rw [show DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F') (phiE F F' z • cEnd c (vE F F')) =
      phiE F F' z • cEnd c (vE F F') by rw [map_smul, f1S_cEnd_apply]]
  rw [map_smul, smul_eq_mul]
  change (phiE F F' z * Λ (mu (rk1 (phiE F F') (cEnd c (vE F F'))) k 0)) • vE F F' = _
  rw [rk1_phiE_cEnd_vE, smul_smul, mul_comm]

/-- The row `m = (μ₀, μ₁, …)` in `S(C, F)`. -/
noncomputable def mRow (Λ : SC F F' →ₗ[F] F) : SC F F' :=
  ⟨DartLean.SterS.rowMat' (muRow Λ), R_83.topRow'_mem_sub F _⟩

theorem mRow_mul_mu (Λ : SC F F' →ₗ[F] F) (c : C F F') (k : ℕ) :
    mRow Λ * mu c k 0 = mu (muRow Λ k * c) 0 0 :=
  Subtype.ext (topRow'_mul_muAt _ c k 0)

/-- **`m b ε = Λ(b ε) ε`.** -/
theorem mRow_mul_mul_eps (Λ : SC F F' →ₗ[F] F) (b : SC F F') :
    mRow Λ * (b * eps F F') = D (Λ (b * eps F F')) * eps F F' := by
  rw [mul_eps, Finset.mul_sum, map_sum, ← Dhom_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mRow_mul_mu, muRow_mul, ← D_mul_mu, Dhom_apply]
  rfl

/-! ### Baer's criterion for `ε S` -/

/-- **`ε S` is an injective right `S(C, F)`-module**, in Baer form: a right-linear map from a right
ideal into `ε S` is left multiplication by an element. -/
theorem baer_eps (T : Ideal (SC F F')ᵐᵒᵖ) (g : T →ₗ[(SC F F')ᵐᵒᵖ] (SC F F')ᵐᵒᵖ)
    (hg : ∀ x, eps F F' * (g x).unop = (g x).unop) :
    ∃ m : SC F F', ∀ x : T, (g x).unop = m * x.val.unop := by
  -- right linearity of `h = unop ∘ g`
  have hlin : ∀ (x : T) (d : SC F F'),
      (g (MulOpposite.op d • x)).unop = (g x).unop * d := by
    intro x d
    rw [map_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
  -- the subspace `U = {u ∈ T | u ε = u}`
  let U : Submodule F (SC F F') :=
    { carrier := {u | MulOpposite.op u ∈ T ∧ u * eps F F' = u}
      add_mem' := fun {u v} hu hv => ⟨by rw [MulOpposite.op_add]; exact T.add_mem hu.1 hv.1,
        by rw [add_mul, hu.2, hv.2]⟩
      zero_mem' := ⟨by rw [MulOpposite.op_zero]; exact T.zero_mem, zero_mul _⟩
      smul_mem' := fun lam u hu => ⟨by
          rw [smul_eq_D_mul, D_comm, MulOpposite.op_mul]
          exact T.mul_mem_left _ hu.1,
        by rw [smul_eq_D_mul, mul_assoc, hu.2]⟩ }
  have hUT : ∀ u : U, MulOpposite.op (u : SC F F') ∈ T := fun u => u.property.1
  let Λ₀ : U →ₗ[F] F :=
    { toFun := fun u => kappa (g ⟨MulOpposite.op (u : SC F F'), hUT u⟩).unop
      map_add' := fun u v => by
        have : (⟨MulOpposite.op ((u + v : U) : SC F F'), hUT (u + v)⟩ : T) =
            ⟨MulOpposite.op (u : SC F F'), hUT u⟩ + ⟨MulOpposite.op (v : SC F F'), hUT v⟩ :=
          Subtype.ext (MulOpposite.op_add _ _)
        rw [this, map_add, MulOpposite.unop_add, kappa_add]
      map_smul' := fun lam u => by
        have : (⟨MulOpposite.op ((lam • u : U) : SC F F'), hUT (lam • u)⟩ : T) =
            MulOpposite.op (D (F' := F') lam) • ⟨MulOpposite.op (u : SC F F'), hUT u⟩ := by
          apply Subtype.ext
          change MulOpposite.op (D (F' := F') lam * (u : SC F F')) =
            MulOpposite.op (D (F' := F') lam) * _
          rw [D_comm, MulOpposite.op_mul]
        rw [this, hlin, kappa_mul_D]
        rfl }
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend Λ₀
  refine ⟨mRow Λ, fun x => ?_⟩
  by_contra hne
  obtain ⟨b, hb⟩ := exists_mul_eps_ne_zero (sub_ne_zero.mpr hne)
  apply hb
  set u : SC F F' := x.val.unop * b * eps F F' with hu
  have huT : MulOpposite.op u ∈ T := by
    rw [hu, mul_assoc, MulOpposite.op_mul]
    exact T.mul_mem_left _ x.property
  have hue : u * eps F F' = u := by rw [hu, mul_assoc, eps_idem (F := F) (F' := F')]
  have hxu : (⟨MulOpposite.op u, huT⟩ : T) = MulOpposite.op (b * eps F F') • x := by
    apply Subtype.ext
    change MulOpposite.op u = MulOpposite.op (b * eps F F') * x.val
    rw [hu, mul_assoc, MulOpposite.op_mul, MulOpposite.op_unop]
  -- `h u = Λ(u) ε`
  have hhu : (g ⟨MulOpposite.op u, huT⟩).unop = D (Λ u) * eps F F' := by
    have h1 : (g ⟨MulOpposite.op u, huT⟩).unop * eps F F' = (g ⟨MulOpposite.op u, huT⟩).unop := by
      rw [← hlin]
      congr 2
      apply Subtype.ext
      change MulOpposite.op (eps F F') * MulOpposite.op u = MulOpposite.op u
      rw [← MulOpposite.op_mul, hue]
    have h2 := hg ⟨MulOpposite.op u, huT⟩
    have hΛu : Λ u = Λ₀ ⟨u, huT, hue⟩ := by
      rw [← hΛ]
      rfl
    rw [hΛu]
    change _ = D (kappa (g ⟨MulOpposite.op u, huT⟩).unop) * eps F F'
    rw [← eps_mul_mul_eps, h2, h1]
  rw [sub_mul, sub_mul, mul_assoc ((g x).unop), ← hlin, ← hxu, hhu, mul_assoc (mRow Λ),
    mul_assoc (mRow Λ), mRow_mul_mul_eps, ← hu, sub_self]

end R_83.SterSMU

end DartLean
