module

public import DartLean.Slop.Rings.R_142.Def
public import DartLean.Slop.Rings.R_93.LocalMatricial

@[expose] public section

namespace DartLean

open scoped TensorProduct

/-! # `RING_000142` is **unit regular** (`PROP_000013`)

`R_142 = S ⊗_ℚ S`, `S = R_93`. An element `x = Σ aᵢ ⊗ bᵢ` involves finitely many elements of `S`,
which all lie in the range of one `ℚ`-algebra map `φ : Mₙ(ℚ) × ℚ → S`
(`R_93.exists_algHom`). So `x` lies in the range of `φ ⊗ φ`, whose domain
`(Mₙ(ℚ) × ℚ) ⊗ (Mₙ(ℚ) × ℚ) ≅ M_{n²}(ℚ) × Mₙ(ℚ) × Mₙ(ℚ) × ℚ` is semisimple
(`UnitRegularLocal.isSemisimpleRing_tensor_matrix_prod`), hence unit-regular; units map to units
(`UnitRegularLocal.isUnitRegular_of_forall_mem_range`). -/

namespace R_142Local

/-- Every `x ∈ R_93 ⊗ R_93` lies in the range of `φ ⊗ φ` as soon as the range of `φ` contains a
certain finite set of elements of `R_93`. -/
theorem exists_finset (x : R_142) : ∃ s : Finset R_93, ∀ (A : Type) [Ring A] [Algebra ℚ A]
    (φ : A →ₐ[ℚ] R_93), (∀ a ∈ s, a ∈ φ.range) →
      x ∈ (Algebra.TensorProduct.map φ φ).range := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨{a, b}, fun A _ _ φ hφ => ?_⟩
    obtain ⟨a', rfl⟩ := hφ a (by simp)
    obtain ⟨b', rfl⟩ := hφ b (by simp)
    exact ⟨a' ⊗ₜ b', by simp⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun A _ _ φ hφ => Subalgebra.add_mem _ (hs A φ fun a ha => hφ a ?_)
      (ht A φ fun a ha => hφ a ?_)⟩
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ ha

end R_142Local

/-- **`PROP_000013` holds for `RING_000142`.** -/
@[dart_ring_property]
theorem P_13_R_142 : P_13 R_142 := by
  refine p₁₃_iff_isUnitRegular.mpr
    (UnitRegularLocal.isUnitRegular_of_forall_mem_range.{0, 0} fun x => ?_)
  obtain ⟨s, hs⟩ := R_142Local.exists_finset x
  obtain ⟨n, φ, hφ⟩ := R_93.exists_algHom s
  obtain ⟨b, hb⟩ := hs _ φ hφ
  have := UnitRegularLocal.isSemisimpleRing_tensor_matrix_prod ℚ n
  exact ⟨_, inferInstance, (Algebra.TensorProduct.map φ φ).toRingHom,
    isUnitRegular_of_isSemisimpleRing _, b, hb⟩

end DartLean
