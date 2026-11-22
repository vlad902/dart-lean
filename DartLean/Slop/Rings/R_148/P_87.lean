module

public import DartLean.Slop.Rings.R_158.Properties
public import DartLean.Slop.Rings.R_148.Def
public import DartLean.Slop.OreExtension.SkewPolynomialConstantCoeff

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000148` is not left coherent (`PROP_000087`)

The constant-coefficient map `R = T[Y; σ] → T` is a ring map, so the constant terms of a
finitely generated left ideal `R·F` form the finitely generated ideal `T·F₀` of `T`.  For the
left annihilator `l(x₀)` of `x₀ ∈ T ⊆ R`, those constant terms are exactly `ann_T(x₀)`
(`t ∈ ann_T(x₀)` gives `C t ∈ l(x₀)`; conversely `f x₀ = 0` gives `f₀ x₀ = 0`), and
`ann_T(x₀)` is not finitely generated (`R_158.not_fg_leftAnnihilator_x0` in
`Rings/R_158/Properties.lean`).  So `R x₀` is not finitely presented. -/

namespace R_148

open DartLean.SkewPolynomial

theorem constantCoeffHom_mem_span {F : Set (SkewPolynomial R_158)} {g : SkewPolynomial R_158}
    (hg : g ∈ Ideal.span F) : constantCoeffHom g ∈ Ideal.span (constantCoeffHom '' F) := by
  induction hg using Submodule.span_induction with
  | mem f hf => exact Ideal.subset_span ⟨f, hf, rfl⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul c a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha

end R_148

open R_148 DartLean.SkewPolynomial in
/-- **`RING_000148` is not left coherent** (`PROP_000087`, `lacks:2`). -/
@[dart_ring_property]
theorem not_P_87_left_R_148 : ¬ P_87.left R_148 := by
  classical
  refine DartLean.not_P_87_left_of_not_fg_leftAnnihilator' (R := SkewPolynomial R_158)
    (g := SkewPolynomial.C (R_158.x 0)) ?_
  rintro ⟨F, hF⟩
  refine R_158.not_fg_leftAnnihilator_x0 ⟨F.image constantCoeffHom, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_image, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hf' : f ∈ leftAnnihilator ({SkewPolynomial.C (R_158.x 0)} : Set (SkewPolynomial R_158)) :=
      hF ▸ Submodule.subset_span hf
    rw [mem_leftAnnihilator_singleton] at hf'
    rw [SetLike.mem_coe, mem_leftAnnihilator_singleton]
    have := congrArg constantCoeffHom hf'
    rwa [map_mul, map_zero, constantCoeffHom_apply (SkewPolynomial.C _),
      SkewPolynomial.coeff_C_zero] at this
  · intro t ht
    rw [mem_leftAnnihilator_singleton] at ht
    have hC : SkewPolynomial.C t ∈
        leftAnnihilator ({SkewPolynomial.C (R_158.x 0)} : Set (SkewPolynomial R_158)) := by
      rw [mem_leftAnnihilator_singleton, ← SkewPolynomial.C_mul, ht, SkewPolynomial.C_0]
    rw [← hF] at hC
    have := constantCoeffHom_mem_span hC
    rwa [constantCoeffHom_apply, SkewPolynomial.coeff_C_zero, ← Finset.coe_image] at this

end DartLean
