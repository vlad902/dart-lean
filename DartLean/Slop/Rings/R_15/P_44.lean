module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.Rings.R_15.Def

@[expose] public section

namespace DartLean

private abbrev M := ℕ →₀ ℚ

/-- `M` splits as `M × M` (via the countable basis splitting along `ℕ ≃ ℕ ⊕ ℕ`), the classical
input to the failure of invariant basis number for the endomorphism ring of a countably-infinite
dimensional space. -/
private noncomputable def splitEquiv : M ≃ₗ[ℚ] M × M :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℚ)

private noncomputable def ι₁ : Module.End ℚ M := splitEquiv.symm.toLinearMap ∘ₗ LinearMap.inl ℚ M M
private noncomputable def ι₂ : Module.End ℚ M := splitEquiv.symm.toLinearMap ∘ₗ LinearMap.inr ℚ M M
private noncomputable def π₁ : Module.End ℚ M := LinearMap.fst ℚ M M ∘ₗ splitEquiv.toLinearMap
private noncomputable def π₂ : Module.End ℚ M := LinearMap.snd ℚ M M ∘ₗ splitEquiv.toLinearMap

private theorem π₁_comp_ι₁ : π₁ ∘ₗ ι₁ = LinearMap.id := by
  simp [π₁, ι₁, LinearMap.comp_assoc, LinearMap.fst_comp_inl]

private theorem π₂_comp_ι₂ : π₂ ∘ₗ ι₂ = LinearMap.id := by
  simp [π₂, ι₂, LinearMap.comp_assoc, LinearMap.snd_comp_inr]

private theorem π₂_comp_ι₁ : π₂ ∘ₗ ι₁ = 0 := by
  simp [π₂, ι₁, LinearMap.comp_assoc, LinearMap.snd_comp_inl]

private theorem π₁_comp_ι₂ : π₁ ∘ₗ ι₂ = 0 := by
  simp [π₁, ι₂, LinearMap.comp_assoc, LinearMap.fst_comp_inr]

private theorem inl_fst_add_inr_snd (p : M × M) :
    LinearMap.inl ℚ M M (LinearMap.fst ℚ M M p) + LinearMap.inr ℚ M M (LinearMap.snd ℚ M M p) =
      p := by
  simp

private theorem ι₁_comp_π₁_add_ι₂_comp_π₂ : ι₁ ∘ₗ π₁ + ι₂ ∘ₗ π₂ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, ι₁, ι₂, π₁, π₂,
    LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
  rw [← map_add, inl_fst_add_inr_snd, splitEquiv.symm_apply_apply]

/-- `Ψ x = (x * ι₁, x * ι₂)`, i.e. right multiplication by `(ι₁, ι₂)` — automatically linear over
the left-regular module structure on `Module.End ℚ M` since ring multiplication is associative.
(Everything here is stated for `Module.End ℚ M` rather than `R_15` directly, since `R_15` isn't
reducible enough for Lean to see it as a function type at elaboration time; the two are defeq, so
casting the finished `LinearEquiv` to `R_15` at the very end, as a whole term rather than a partial
application, works fine.) -/
private noncomputable def Ψ : Module.End ℚ M →ₗ[Module.End ℚ M] (Module.End ℚ M × Module.End ℚ M) :=
  (LinearMap.mulRight (Module.End ℚ M) ι₁).prod (LinearMap.mulRight (Module.End ℚ M) ι₂)

/-- `Φ (g, h) = g * π₁ + h * π₂`. -/
private noncomputable def Φ : (Module.End ℚ M × Module.End ℚ M) →ₗ[Module.End ℚ M] Module.End ℚ M :=
  (LinearMap.mulRight (Module.End ℚ M) π₁).coprod (LinearMap.mulRight (Module.End ℚ M) π₂)

private theorem Ψ_comp_Φ : Ψ ∘ₗ Φ = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨g, h⟩
  have h1 : π₁ * ι₁ = (1 : Module.End ℚ M) := π₁_comp_ι₁
  have h2 : π₂ * ι₁ = (0 : Module.End ℚ M) := π₂_comp_ι₁
  have h3 : π₁ * ι₂ = (0 : Module.End ℚ M) := π₁_comp_ι₂
  have h4 : π₂ * ι₂ = (1 : Module.End ℚ M) := π₂_comp_ι₂
  simp only [LinearMap.comp_apply, Ψ, Φ, LinearMap.coprod_apply, LinearMap.prod_apply,
    LinearMap.mulRight_apply, Function.prod, LinearMap.id_apply]
  refine Prod.ext ?_ ?_
  · change (g * π₁ + h * π₂) * ι₁ = g
    rw [add_mul, mul_assoc, mul_assoc, h1, h2, mul_one, mul_zero, add_zero]
  · change (g * π₁ + h * π₂) * ι₂ = h
    rw [add_mul, mul_assoc, mul_assoc, h3, h4, mul_zero, mul_one, zero_add]

private theorem Φ_comp_Ψ : Φ ∘ₗ Ψ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  have h5 : ι₁ * π₁ + ι₂ * π₂ = (1 : Module.End ℚ M) := ι₁_comp_π₁_add_ι₂_comp_π₂
  simp only [LinearMap.comp_apply, Ψ, Φ, LinearMap.prod_apply, LinearMap.coprod_apply,
    LinearMap.mulRight_apply, Function.prod, LinearMap.id_apply]
  rw [mul_assoc, mul_assoc, ← mul_add, h5, mul_one]

/-- `Module.End ℚ M ≃ₗ (Module.End ℚ M)²`: the endomorphism ring of a countably-infinite-dimensional
space is isomorphic, as a left module over itself, to its own square. -/
private noncomputable def prodEquiv :
    Module.End ℚ M ≃ₗ[Module.End ℚ M] (Module.End ℚ M × Module.End ℚ M) :=
  LinearEquiv.ofLinearMap Ψ Φ Ψ_comp_Φ Φ_comp_Ψ

/-- `(Fin 1 → Module.End ℚ M) ≃ₗ (Fin 2 → Module.End ℚ M)`: `R_15` fails invariant basis number. -/
private noncomputable def finEquiv :
    (Fin 1 → Module.End ℚ M) ≃ₗ[Module.End ℚ M] (Fin 2 → Module.End ℚ M) :=
  (LinearEquiv.funUnique (Fin 1) (Module.End ℚ M) (Module.End ℚ M)).trans
    (prodEquiv.trans (LinearEquiv.finTwoArrow (Module.End ℚ M) (Module.End ℚ M)).symm)

/-- **`PROP_000044` ("invariant basis number") fails for `RING_000015`**: the
countably-infinite-dimensional splitting `(Fin 1 → Module.End ℚ M) ≃ₗ (Fin 2 → Module.End ℚ M)`
witnesses a rank ambiguity.  `P_44` is symmetric, so this is DART's single cell;
`R_15_op_not_invariantBasisNumber` below re-derives the right-handed reading independently. -/
@[dart_ring_property]
theorem not_P_44_R_15 : ¬ P_44 R_15 := by
  dsimp [P_44]
  exact fun h => absurd (h.eq_of_fin_equiv finEquiv) (by decide)

/-- The right-handed reading: `RING_000015ᵐᵒᵖ` fails invariant basis number too.  Not a separate
DART cell (`P_44` is symmetric — see `not_P_44_R_15`), kept as an independent confirmation.  The
mirror-image data for the opposite ring: in `R_15ᵐᵒᵖ` the four elements
`(op π₁, op π₂, op ι₁, op ι₂)` satisfy the same splitting relations as `(ι₁, ι₂, π₁, π₂)` do in
`R_15`, since `op` reverses products. So `R_15ᵐᵒᵖ` fails invariant basis number too, i.e. `R_15` also
has no invariant basis number as a *right* module over itself. -/
theorem R_15_op_not_invariantBasisNumber : ¬ P_44.right R_15 := by
  dsimp [P_44, RingProperty.right]
  have e₁ : MulOpposite.op (ι₁ : R_15) * MulOpposite.op (π₁ : R_15) = 1 := by
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (π₁_comp_ι₁ : π₁ * ι₁ = 1)
  have e₂ : MulOpposite.op (ι₁ : R_15) * MulOpposite.op (π₂ : R_15) = 0 := by
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (π₂_comp_ι₁ : π₂ * ι₁ = 0)
  have e₃ : MulOpposite.op (ι₂ : R_15) * MulOpposite.op (π₁ : R_15) = 0 := by
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (π₁_comp_ι₂ : π₁ * ι₂ = 0)
  have e₄ : MulOpposite.op (ι₂ : R_15) * MulOpposite.op (π₂ : R_15) = 1 := by
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (π₂_comp_ι₂ : π₂ * ι₂ = 1)
  have e₅ : MulOpposite.op (π₁ : R_15) * MulOpposite.op (ι₁ : R_15) +
      MulOpposite.op (π₂ : R_15) * MulOpposite.op (ι₂ : R_15) = 1 := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add]
    exact congrArg MulOpposite.op
      (ι₁_comp_π₁_add_ι₂_comp_π₂ : ι₁ * π₁ + ι₂ * π₂ = 1)
  exact not_invariantBasisNumber_of_split e₁ e₂ e₃ e₄ e₅

end DartLean
