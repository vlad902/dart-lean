module

public import DartLean.Slop.Endomorphism.EndFullyPrime
public import DartLean.Slop.Rings.R_93.Def

@[expose] public section

namespace DartLean

/-! # Rank-one elements of `RING_000093`

`R_93 = ℚ·1 ⊕ S`, with `S` the finite-rank endomorphisms of `V = ℕ →₀ ℚ`.  This file packages the
rank-one endomorphisms `ψ ⊗ w` as elements of `R_93` (`rankOneElt`), and shows that every element
of `S` is a finite sum of them (`exists_sum_rankOneElt`,
`EndFullyPrime.exists_sum_smulRight_of_fg`). -/

namespace R_93

/-- A rank-one endomorphism, as an element of `R_93` (it has finite rank, so lies in `S`). -/
noncomputable def rankOneElt (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (w : ℕ →₀ ℚ) : R_93 :=
  ⟨LinearMap.smulRight ψ w, by
    refine R_58S_le_R_93Sub (mem_R_58S.mpr ((Submodule.fg_span_singleton w).of_le ?_))
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨ψ x, rfl⟩⟩

@[simp] theorem toEnd_rankOneElt (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (w : ℕ →₀ ℚ) :
    R_93.toEnd (rankOneElt ψ w) = LinearMap.smulRight ψ w := rfl

theorem toEnd_algebraMap (q : ℚ) :
    R_93.toEnd (algebraMap ℚ R_93 q) = algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q :=
  R_93Sub.val.commutes q

theorem smulRight_mem_range (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (w : ℕ →₀ ℚ) :
    LinearMap.smulRight ψ w ∈ Set.range R_93.toEnd := ⟨rankOneElt ψ w, rfl⟩

/-- Every element of `R_93` whose underlying endomorphism has finite rank is a finite sum of
rank-one elements of `R_93`. -/
theorem exists_sum_rankOneElt {z : R_93} (hz : R_93.toEnd z ∈ R_58S) :
    ∃ (n : ℕ) (ψ : Fin n → ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) (w : Fin n → (ℕ →₀ ℚ)),
      z = ∑ i, rankOneElt (ψ i) (w i) := by
  obtain ⟨n, ψ, w, hsum⟩ :=
    EndFullyPrime.exists_sum_smulRight_of_fg (K := ℚ) (V := ℕ →₀ ℚ) (mem_R_58S.mp hz)
  refine ⟨n, ψ, w, R_93.toEnd_injective ?_⟩
  rw [hsum, map_sum]
  rfl

end R_93

end DartLean
