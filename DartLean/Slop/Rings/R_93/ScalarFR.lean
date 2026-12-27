module

public import DartLean.Slop.Rings.R_93.RankOne
public import DartLean.Slop.Endomorphism.EndFinsupp

@[expose] public section

namespace DartLean

/-! # `RING_000093` as a "scalar + finite rank" ring

The three hypotheses of `DartLean/Slop/Endomorphism/ScalarPlusFiniteRank.lean` for `R_93 = ℚ·1 + S`. -/

namespace R_93

open EndFinsupp

/-- The inclusion `R_93 ↪ End_ℚ(ℚ^{(ℕ)})` as a `ℚ`-algebra map. -/
noncomputable def toEndAlg : R_93 →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ) := R_93Sub.val

theorem toEndAlg_injective : Function.Injective toEndAlg := Subtype.val_injective

theorem toEndAlg_rankOne (i : ℕ) (w : ℕ →₀ ℚ) : ∃ a : R_93, toEndAlg a = rankOne i w :=
  ⟨rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) w, rfl⟩

theorem toEndAlg_fr (x : R_93) : ∃ q : ℚ,
    (LinearMap.range (toEndAlg x - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q)).FG := by
  obtain ⟨q, hq⟩ := mem_R_93Sub.mp x.property
  exact ⟨q, mem_R_58S.mp hq⟩

end R_93

end DartLean
