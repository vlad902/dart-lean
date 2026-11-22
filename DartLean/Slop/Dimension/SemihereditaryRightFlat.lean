module

public import DartLean.Slop.RingTheorems.T_100250

@[expose] public section

universe u v w

open CategoryTheory Limits

namespace DartLean

/-! # A left semihereditary ring has right weak global dimension `≤ 1`

Without `Tor` (so without the symmetry of weak global dimension), directly from Lazard's
equational criterion:

* `isFlat_op_of_injective_pi` — over a left semihereditary ring `R`, **every right module that
  embeds in a product `κ → R` of copies of `R_R` is flat** (as an `Rᵐᵒᵖ`-module).  Given a
  relation `∑ᵢ yᵢ aᵢ = 0`, the kernel of `Rˡ → R, v ↦ ∑ vᵢ aᵢ` is a direct summand of `Rˡ`
  (its image `∑ R aᵢ` is a f.g. left ideal, hence projective); the projection onto it is right
  multiplication by an idempotent matrix `E` with `E a = 0`, and every row vector killed by `a`
  is fixed by `E`.  So `y = y E` with `E a = 0` is the required trivialisation — coordinatewise
  in `κ`.
* `weakGlobalDim_op_le_one_of_P_71_left` — **left semihereditary ⟹ `w.gl.dim Rᵐᵒᵖ ≤ 1`.**
* `P_71_right_of_P_71_left_of_P_87_right` — **left semihereditary ∧ right coherent ⟹ right
  semihereditary** (Chase/T_100250 on the right; the generalization of Faith–Page 3.31.1 (ii ⇒ iv)
  needing neither FPF nor nonsingularity). -/

variable {R : Type u} [Ring R]

/-- **Over a left semihereditary ring, every right module embedding in a product of copies of
`R_R` is flat** (Lazard's criterion, any `κ`). -/
theorem isFlat_op_of_injective_pi (hR : P_71.left R) {κ : Type v} {K : Type w} [AddCommGroup K]
    [Module Rᵐᵒᵖ K] (j : K →ₗ[Rᵐᵒᵖ] (κ → Rᵐᵒᵖ)) (hj : Function.Injective j) :
    IsFlat Rᵐᵒᵖ K := by
  classical
  intro l f x hx
  set a : Fin l → R := fun i ↦ (f i).unop with ha_def
  set φ : (Fin l → R) →ₗ[R] R := Fintype.linearCombination R a with hφ
  have hφapp : ∀ v, φ v = ∑ i, v i * a i := fun v ↦ by
    simp [hφ, Fintype.linearCombination_apply, smul_eq_mul]
  have hLfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map φ
  have : Module.Projective R (LinearMap.range φ) := hR _ hLfg
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
    φ.surjective_rangeRestrict
  set π : (Fin l → R) →ₗ[R] (Fin l → R) := LinearMap.id - s ∘ₗ φ.rangeRestrict with hπ
  have hφπ : ∀ v, φ (π v) = 0 := fun v ↦ by
    have h1 : φ.rangeRestrict (s (φ.rangeRestrict v)) = φ.rangeRestrict v :=
      congrArg (fun g ↦ g (φ.rangeRestrict v)) hs
    have h2 : φ (s (φ.rangeRestrict v)) = φ v := congrArg Subtype.val h1
    simp [hπ, h2]
  have hπfix : ∀ v, φ v = 0 → π v = v := fun v hv ↦ by
    have : φ.rangeRestrict v = 0 := Subtype.ext hv
    simp [hπ, this]
  set E : Fin l → Fin l → R := fun i k ↦ π (fun m ↦ if i = m then 1 else 0) k with hE
  have hπapp : ∀ v k, π v k = ∑ i, v i * E i k := fun v k ↦ by
    conv_lhs => rw [pi_eq_sum_univ v, map_sum]
    simp [hE, Finset.sum_apply, smul_eq_mul]
  have hEa : ∀ i, ∑ k, E i k * a k = 0 := fun i ↦ by
    rw [← hφapp]; exact hφπ _
  refine isTrivialRelation_of_fintype (fun i k ↦ MulOpposite.op (E k i)) x (fun i ↦ ?_)
    (fun k ↦ ?_)
  · apply hj
    rw [map_sum]
    funext c
    set v : Fin l → R := fun i ↦ (j (x i) c).unop with hv
    have hrel : φ v = 0 := by
      rw [hφapp]
      have := congrArg (fun g ↦ (g c).unop) (congrArg j hx)
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_zero] at this
      simpa [hv, ha_def] using this
    have hfix := congrFun (hπfix v hrel) i
    rw [hπapp] at hfix
    apply MulOpposite.unop_injective
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.unop_sum,
      MulOpposite.unop_mul, MulOpposite.unop_op]
    simpa [hv] using hfix.symm
  · apply MulOpposite.unop_injective
    simp only [Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_zero]
    exact hEa k

/-- **A left semihereditary ring has right weak global dimension `≤ 1`**: for any right module
`M`, the kernel of `(M →₀ R) → M` embeds in `M → R`, hence is flat by
`isFlat_op_of_injective_pi`. -/
theorem weakGlobalDim_op_le_one_of_P_71_left (hR : P_71.left R) : weakGlobalDim Rᵐᵒᵖ ≤ 1 := by
  have hcast : ((1 : ℕ) : WithBot ℕ∞) = 1 := by norm_num
  rw [← hcast, weakGlobalDim_le_natCast_iff]
  intro M
  refine ⟨ModuleCat.of Rᵐᵒᵖ (M →₀ Rᵐᵒᵖ),
    ModuleCat.ofHom (Finsupp.linearCombination Rᵐᵒᵖ (id : M → M)), isFlat_finsupp _, ?_, ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    exact Finsupp.linearCombination_id_surjective Rᵐᵒᵖ M
  · rw [hasFlatDimensionLT_one_iff']
    set ι := (kernel.ι (ModuleCat.ofHom (Finsupp.linearCombination Rᵐᵒᵖ (id : M → M)))).hom
    have hι : Function.Injective ι := (ModuleCat.mono_iff_injective _).mp inferInstance
    exact fun {_ _ _} hx ↦ isFlat_op_of_injective_pi hR (Finsupp.lcoeFun ∘ₗ ι)
      (DFunLike.coe_injective.comp hι) hx

/-- **Left semihereditary ∧ right coherent ⟹ right semihereditary** (any ring). -/
theorem P_71_right_of_P_71_left_of_P_87_right (h71 : P_71.left R) (h87 : P_87.right R) :
    P_71.right R :=
  T_100250_le (R := Rᵐᵒᵖ) ⟨h87, weakGlobalDim_op_le_one_of_P_71_left h71⟩

end DartLean
