module

public import DartLean.Slop.Rings.R_93.Def
public import DartLean.Slop.Regular.UnitRegularLocal

@[expose] public section

namespace DartLean

/-! # Local matricial structure of `RING_000093`

`R_93 = ℚ·1 + S ⊆ End_ℚ(V)`, `S` the finite-rank operators. Finitely many elements
`aᵢ = qᵢ + fᵢ` (`fᵢ ∈ S`) admit a splitting `V = E ⊕ E'` with `E` finite-dimensional,
`range fᵢ ≤ E` and `fᵢ(E') = 0` (`UnitRegularLocal.exists_isCompl_of_fg`), so they all lie in the
image of the `ℚ`-algebra map `Mₙ(ℚ) × ℚ ≅ End E × ℚ → R_93`, `(g, λ) ↦ g ⊕ λ·1_{E'}`
(`R_93.exists_algHom`). -/

namespace R_93

/-- **Local matricial structure of `R_93`.** Every finite subset of `R_93` lies in the range of a
`ℚ`-algebra homomorphism `Mₙ(ℚ) × ℚ → R_93`. -/
theorem exists_algHom (s : Finset R_93) :
    ∃ n : ℕ, ∃ φ : Matrix (Fin n) (Fin n) ℚ × ℚ →ₐ[ℚ] R_93, ∀ a ∈ s, a ∈ φ.range := by
  classical
  let fpart : R_93 → Module.End ℚ (ℕ →₀ ℚ) := fun a =>
    R_93.toEnd a - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) (R_93.scalarPart a)
  obtain ⟨E, E', hEfg, hc, hEE'⟩ := UnitRegularLocal.exists_isCompl_of_fg (s.image fpart)
    (fun f hf => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hf
      exact mem_R_58S.mp (R_93.sub_scalarPart_mem a))
  have : Module.Finite ℚ E := Module.Finite.iff_fg.mpr hEfg
  let b := Module.finBasis ℚ E
  let Φ := UnitRegularLocal.blockHomMat hc b
  have hmem : ∀ p, Φ p ∈ R_93Sub := fun p =>
    ⟨p.2, mem_R_58S.mpr (hEfg.of_le (UnitRegularLocal.range_blockHomMat_sub_le hc b p))⟩
  refine ⟨_, Φ.codRestrict R_93Sub hmem, fun a ha => ?_⟩
  obtain ⟨hr, hk⟩ := hEE' (fpart a) (Finset.mem_image_of_mem _ ha)
  obtain ⟨p, hp⟩ := UnitRegularLocal.exists_blockHomMat_eq hc b hr hk
  refine ⟨p + algebraMap ℚ _ (R_93.scalarPart a), ?_⟩
  apply Subtype.ext
  change Φ _ = R_93.toEnd a
  rw [map_add, AlgHom.commutes, hp]
  simp [fpart]

end R_93

end DartLean
