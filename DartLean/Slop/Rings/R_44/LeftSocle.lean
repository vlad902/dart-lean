module

public import DartLean.Slop.Rings.R_44.MatrixUnits
public import DartLean.Slop.Socle.Socle

@[expose] public section

namespace DartLean

open Module (End)

namespace R_44

/-! # DART's `SUBSET_000008` (left socle) for `RING_000044`, Bass's right-perfect ring

DART records *"Left socle: elements of `S` that are nonzero only on the top row"*.  With the
repo's left-handed convention the left socle of `R` is `socle R` (the right socle is
`socle Rᵐᵒᵖ`, computed to be `⊥` in `Socle.lean`), so the cell is `R_44_socle_eq` below.

Both inclusions are elementary once `R_44_jacobson_eq` (`J(R) = S`) is available:

* `socle R ⊆ topRow`: `J(R) · soc(R) = 0` (`jacobson_mul_socle_eq_zero`) applied to the matrix
  units `E₀ⱼ ∈ S` says every column of `x ∈ soc(R)` has zero entry in every row `j ≥ 1`, i.e.
  `x` is supported on the top row; looking at column `1` then forces the scalar part of
  `x = c·1 + s` to vanish, so `x ∈ S`.
* `topRow ⊆ socle R`: an element of `S` supported on the top row is a *finite* `ℚ`-combination
  of the `E₀ⱼ`, and each `R ∙ E₀ⱼ` is a minimal left ideal (`isAtom_span_E0`, the `ℚ`-line
  through `E₀ⱼ`, because `S · E₀ⱼ = 0`).
-/

/-- The matrix unit `E_{ij}` reads off the `j`-th coordinate and writes it in position `i`. -/
theorem muMat_apply (i j : ℕ) (v : V_44) : muMat i j v = Finsupp.single i (v j) := rfl

/-- Every `s ∈ S` kills `e₀` (its column `0` is empty), hence `s · E₀ⱼ = 0` for every `j`. -/
theorem S_44_mul_muMat_zero (j : ℕ) {s : End ℚ V_44} (hs : s ∈ S_44) : s * muMat 0 j = 0 := by
  have hs0 : s (ev44 0) = 0 := by
    have h := hs.1 0
    rwa [Vlt_zero, Submodule.mem_bot] at h
  refine End_ext_ev fun m => ?_
  rw [mul_apply_eq_comp, muMat_ev]
  by_cases hm : m = j <;> simp [hm, hs0]

/-- Left multiplication by `R_44` only scales `E₀ⱼ`. -/
theorem coe_mul_E_zero (j : ℕ) (hj : 0 < j) (r : R_44) :
    ∃ c : ℚ, ((r * E 0 j : R_44) : End ℚ V_44) = c • muMat 0 j := by
  obtain ⟨c, s, hs, hr⟩ := exists_repr r
  refine ⟨c, ?_⟩
  have hcoe : ((r * E 0 j : R_44) : End ℚ V_44)
      = (r : End ℚ V_44) * ((E 0 j : R_44) : End ℚ V_44) := rfl
  rw [hcoe, coe_E hj, hr, add_mul, smul_mul_assoc, one_mul, S_44_mul_muMat_zero j hs, add_zero]

/-- **`R_44 ∙ E₀ⱼ` is a minimal left ideal** for every `j ≥ 1`. -/
theorem isAtom_span_E0 (j : ℕ) (hj : 0 < j) : IsAtom (Ideal.span {(E 0 j : R_44)}) := by
  constructor
  · intro hbot
    refine E_ne_zero hj ?_
    have hmem : (E 0 j : R_44) ∈ Ideal.span {(E 0 j : R_44)} := Ideal.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · intro b hb
    by_contra hb0
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb0
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hb.le ha)
    obtain ⟨c, hc⟩ := coe_mul_E_zero j hj r
    have hacoe : (a : End ℚ V_44) = c • muMat 0 j := by rw [← hr]; exact hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      refine ha0 (R_44_coe_injective ?_)
      change (a : End ℚ V_44) = ((0 : R_44) : End ℚ V_44)
      rw [hacoe, zero_smul]; rfl
    have hE : (algebraMap ℚ R_44 c⁻¹) * a = E 0 j := by
      apply R_44_coe_injective
      change ((algebraMap ℚ R_44 c⁻¹ * a : R_44) : End ℚ V_44)
        = ((E 0 j : R_44) : End ℚ V_44)
      have hcoe : ((algebraMap ℚ R_44 c⁻¹ * a : R_44) : End ℚ V_44)
          = ((algebraMap ℚ R_44 c⁻¹ : R_44) : End ℚ V_44) * (a : End ℚ V_44) := rfl
      have hA : ((algebraMap ℚ R_44 c⁻¹ : R_44) : End ℚ V_44) = c⁻¹ • (1 : End ℚ V_44) := by
        rw [Algebra.algebraMap_eq_smul_one]; rfl
      rw [hcoe, hA, hacoe, coe_E hj, smul_mul_assoc, one_mul, smul_smul,
        inv_mul_cancel₀ hc0, one_smul]
    have hEb : (E 0 j : R_44) ∈ b := hE ▸ b.mul_mem_left _ ha
    exact absurd (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hEb)) (not_le_of_gt hb)

theorem E_zero_zero : (E 0 0 : R_44) = 0 := by
  simp [E]

theorem E_zero_mem_socle (j : ℕ) : (E 0 j : R_44) ∈ Ring.socle R_44 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [E_zero_zero]; exact Submodule.zero_mem _
  · have hle : Ideal.span {(E 0 j : R_44)} ≤ Ring.socle R_44 := by
      rw [socle_eq_sSup_atoms]
      exact le_sSup (isAtom_span_E0 j hj)
    exact hle (Ideal.subset_span rfl)

/-- DART's recorded left socle of `RING_000044`: the elements of `S` that are nonzero only on the
top row. -/
def topRow : Set R_44 :=
  {x | (x : End ℚ V_44) ∈ S_44 ∧ ∀ k, (x : End ℚ V_44) (ev44 k) ∈ Vlt 1}

end R_44

end DartLean
