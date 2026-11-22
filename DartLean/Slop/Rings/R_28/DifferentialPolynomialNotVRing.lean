module

public import DartLean.Slop.OreExtension.DifferentialPolynomialPCI
public import DartLean.Slop.RingProperties.P_75.Def

@[expose] public section

namespace DartLean

universe u

/-! # `K[y; δ]` is not a left V ring when `δ` is not onto

Let `K` be a field and `δ` a derivation of `K`.  The left ideal `R y` of `R = K[y; δ]` is maximal
(every `g` is `q y + g₀`, and `g₀ ≠ 0` is a unit), so `S = R ⧸ R y ≅ K` is a simple left module on
which `y` acts as `δ` (`coeff_X_mul_zero`).  If `R` were a left V ring, `S` would be injective
(Villamayor, `P75.baer_of_simple`), so `q y ↦ q · [c]` would extend to `R`; evaluating at `y`
gives `δ s₀ = c` for the constant term `s₀` of a preimage of the image of `1`.  So `c` lies in the
range of `δ`. -/

namespace OrePoly

namespace DiffPCI

variable {K : Type u} [Field K] (δ : OreDerivation K (RingHom.id K))

theorem coeff_mul_X_zero (r : OrePoly δ) : coeff δ (r * X δ) 0 = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← pow_succ, X_pow, coeff_monomial]
  simp

theorem coeff_zero_eq_zero_of_mem_span {g : OrePoly δ} (hg : g ∈ Ideal.span {X δ}) :
    coeff δ g 0 = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hg
  exact coeff_mul_X_zero δ r

theorem sub_C_coeff_mem_span (g : OrePoly δ) :
    g - C δ (coeff δ g 0) ∈ Ideal.span {X δ} := by
  obtain ⟨q, hq⟩ := exists_eq_mul_X_add_C δ g
  refine Ideal.mem_span_singleton'.mpr ⟨q, ?_⟩
  rw [eq_sub_iff_add_eq, ← hq]

theorem isMaximal_span_X : (Ideal.span {X δ} : Ideal (OrePoly δ)).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 => ?_, fun J g hle hg hgJ => ?_⟩
  · have := coeff_zero_eq_zero_of_mem_span δ h1
    rw [one_def, coeff_monomial] at this
    simp at this
  · have h0 : coeff δ g 0 ≠ 0 := fun h0 => by
      apply hg
      have := sub_C_coeff_mem_span δ g
      rwa [h0, map_zero, sub_zero] at this
    have hC : C δ (coeff δ g 0) ∈ J := by
      have h1 := hle (sub_C_coeff_mem_span δ g)
      have h2 := J.sub_mem hgJ h1
      rwa [sub_sub_cancel] at h2
    have := J.mul_mem_left (C δ (coeff δ g 0)⁻¹) hC
    rwa [← map_mul, inv_mul_cancel₀ h0, map_one] at this

/-- **`K[y; δ]` is not a left V ring when `c ∉ range δ`.** -/
theorem not_P_75_left_of_not_mem_range (c : K) (hc : ∀ b : K, δ b ≠ c) :
    ¬ P_75.left (OrePoly δ) := by
  intro hV
  set J : Ideal (OrePoly δ) := Ideal.span {X δ} with hJ
  have hmax : J.IsMaximal := isMaximal_span_X δ
  have : IsSimpleModule (OrePoly δ) (OrePoly δ ⧸ J) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
  have hB : Module.Baer (OrePoly δ) (OrePoly δ ⧸ J) := P75.baer_of_simple hV
  -- `q y ↦ q · [c]`
  have : NoZeroDivisors (OrePoly δ) := noZeroDivisors_of_injective δ Function.injective_id
  have hX0 : X δ ≠ 0 := X_ne_zero δ
  have hinj : Function.Injective (LinearMap.mulRight (OrePoly δ) (X δ)) := fun a b hab => by
    have hd : (a - b) * X δ = 0 := by
      rw [sub_mul]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hX0)
  have hrange : LinearMap.range (LinearMap.mulRight (OrePoly δ) (X δ)) = J := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mulRight_apply, hJ, Ideal.mem_span_singleton']
  let e := LinearEquiv.ofInjective _ hinj
  let f : J →ₗ[OrePoly δ] (OrePoly δ ⧸ J) :=
    LinearMap.toSpanSingleton (OrePoly δ) (OrePoly δ ⧸ J) (Submodule.Quotient.mk (C δ c)) ∘ₗ
      e.symm.toLinearMap ∘ₗ (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap
  obtain ⟨g, hg⟩ := hB J f
  have hXJ : X δ ∈ J := Ideal.subset_span rfl
  have hgX : g (X δ) = Submodule.Quotient.mk (C δ c) := by
    rw [hg (X δ) hXJ]
    have h1 : e.symm ⟨X δ, hrange.symm ▸ hXJ⟩ = 1 := by
      refine e.symm_apply_eq.mpr (Subtype.ext ?_)
      simp [e]
    change (e.symm ⟨X δ, _⟩) • (Submodule.Quotient.mk (C δ c) : OrePoly δ ⧸ J) = _
    rw [h1, one_smul]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (g 1)
  have hgX' : g (X δ) = Submodule.Quotient.mk (X δ * s) := by
    rw [show X δ = X δ • (1 : OrePoly δ) by rw [smul_eq_mul, mul_one], map_smul, ← hs,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, mul_one]
  rw [hgX', Submodule.Quotient.eq] at hgX
  have := coeff_zero_eq_zero_of_mem_span δ hgX
  rw [coeff_sub, coeff_X_mul_zero, coeff_C_zero, sub_eq_zero] at this
  exact hc _ this

end DiffPCI

end OrePoly

end DartLean
