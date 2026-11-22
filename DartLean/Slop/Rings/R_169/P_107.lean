module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_169.Structure

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-- The `ℚ`-linear functional `λ(x) = coeff_{x₁}(F x)` on `R_169`; on `R b₁` it reads off
`λ(r b₁) = ε(r)`. -/
noncomputable def coeffX1 (x : R_169) : ℚ := (F x).coeff (Finsupp.single (VarD169.x 1) 1)

theorem coeffX1_add (x y : R_169) : coeffX1 (x + y) = coeffX1 x + coeffX1 y := by
  simp [coeffX1]

theorem coeffX1_mul_b (r : R_169) : coeffX1 (r * π_169 (X (.b 1))) = ε r := by
  rw [coeffX1, map_mul, F_b, ε_eq, ← zero_add (Finsupp.single (VarD169.x 1) 1), coeff_mul_X,
    constantCoeff_eq]

/-- `f : R b₁ → R`, `r b₁ ↦ r γ` (well defined since `r b₁ = 0 ⟹ r ∈ ℚγ ⟹ r γ = 0`). -/
noncomputable def fb : Ideal.span ({π_169 (X (.b 1))} : Set R_169) →ₗ[R_169] R_169 where
  toFun x := κ (coeffX1 x.val) * γ_R169
  map_add' x y := by simp [coeffX1_add, add_mul]
  map_smul' s x := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.property
    simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
    rw [← hr, ← mul_assoc, coeffX1_mul_b, coeffX1_mul_b, map_mul, mul_left_comm s, mul_γ s,
      ← mul_assoc, mul_comm (κ (ε r)), map_mul]

theorem fb_apply (r : R_169) (h) : fb ⟨r * π_169 (X (.b 1)), h⟩ = r * γ_R169 := by
  change κ (coeffX1 _) * γ_R169 = _
  rw [coeffX1_mul_b]; exact (mul_γ r).symm

theorem range_fb : LinearMap.range fb = Ideal.span ({γ_R169} : Set R_169) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change κ _ * γ_R169 ∈ _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨⟨1 * π_169 (X (.b 1)), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)⟩,
      by rw [fb_apply, one_mul]⟩

end R_169

/-- **`RING_000169` is not left simple-injective** (`PROP_000107`).  The map `R b₁ → R`,
`r b₁ ↦ r γ`, has simple image `ℚγ`; an extension `g` would give `γ = g(b₁) = b₁ g(1) ∈ R b₁`,
which fails (`R_169.γ_notMem_span_b`). -/
@[dart_ring_property]
theorem not_P_107_left_R_169 : ¬ P_107.left R_169 := by
  intro h
  obtain ⟨g, hg⟩ := h _ R_169.fb (by rw [R_169.range_fb, isSimpleModule_iff_isAtom]; exact R_169.isAtom_span_γ)
  have hb : π_169 (X (.b 1)) ∈ Ideal.span ({π_169 (X (.b 1))} : Set R_169) := Ideal.subset_span rfl
  have h1 := hg _ hb
  have h2 : R_169.fb ⟨π_169 (X (.b 1)), hb⟩ = γ_R169 := by
    have := R_169.fb_apply 1 (by rw [one_mul]; exact hb)
    simp only [one_mul] at this
    exact this
  rw [h2, ← mul_one (π_169 (X (.b 1))), ← smul_eq_mul, g.map_smul, smul_eq_mul] at h1
  exact R_169.γ_notMem_span_b 1 (h1 ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

end DartLean
