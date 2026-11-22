module

public import DartLean.Slop.Rings.R_170.Struct
public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra

@[expose] public section

namespace DartLean

namespace R_170

/-! ### The Frobenius form -/

/-- The Frobenius form `λ (c170 a p r s) = p + s` of `R_170`. -/
noncomputable def frob : R_170 →ₗ[ZMod 2] ZMod 2 where
  toFun x := π_170 x + σ_170 x
  map_add' x y := by simp only [map_add]; ring
  map_smul' c x := by
    rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
    · simp
    · simp

@[simp] theorem frob_c170 (a p r s : ZMod 2) : frob (c170 a p r s) = p + s := by
  simp [frob]

/-- `λ` is nondegenerate: pairing against the four basis elements reads off the four
coordinates (`A`, `P`, `E`, `S` pick out `p`, `r`, `s`, `a` respectively). -/
theorem frob_nondegenerate (c : R_170) (h : ∀ b : R_170, frob (b * c) = 0) : c = 0 := by
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective c
  have h1 := h (c170 1 0 0 0)
  have h2 := h (c170 0 0 1 0)
  have h3 := h (c170 0 1 0 0)
  have h4 := h (c170 0 0 0 1)
  rw [c170_mul, frob_c170] at h1 h2 h3 h4
  rw [c170_zero, c170_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h4
  · simpa using h1
  · simpa using h3
  · simpa using h2

/-- **`PROP_000019` (quasi-Frobenius) for `RING_000170`.** -/
@[dart_ring_property]
theorem P_19_R_170 : P_19 R_170 :=
  FrobeniusAlgebra.P_19_of_form (k := ZMod 2) frob frob_nondegenerate


end R_170

end DartLean
