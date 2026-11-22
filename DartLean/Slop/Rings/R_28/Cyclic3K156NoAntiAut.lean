module

public import DartLean.Slop.Rings.R_156.P_162
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

/-! # Cyclic algebras `(L/·, σ', 2)` over an extension `L ⊇ K₁₅₆` have no anti-automorphism

The argument of `not_P_162_R_156` (`DartLean/Slop/Rings/R_156/P_162.lean`), run over any field
`L` with an embedding `i : K₁₅₆ → L` and an automorphism `σ'` of order dividing `3` extending
`σ₁₅₆` (`σ' ∘ i = i ∘ σ₁₅₆`), assuming `2` is not a norm `μ σ'μ σ'²μ` from `L`.  It is used for
`L = K₁₅₆(t)` (the member WD of `RING_000028`).

The anti-automorphism is given unbundled (additive, anti-multiplicative, unital). -/

namespace R_28

variable {L : Type*} [Field L] (i : K156 →+* L) {σ' : L →+* L} [IsCyclic3 L σ' (2 : L)]
  (hσ : ∀ a, σ' (i a) = i (σ156 a))

include hσ

omit [IsCyclic3 L σ' 2] in
theorem root_map {t : K156} (h : σ156Root t) :
    σ' (i t) = i t ^ 2 - 2 ∧ σ' (i t) ≠ i t ∧ σ' (σ' (i t)) ≠ i t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hσ, h1, map_sub, map_pow, map_ofNat]
  · rw [hσ]; exact fun h' => h2 (i.injective h')
  · rw [hσ, hσ]; exact fun h' => h3 (i.injective h')

/-- **No anti-automorphism.** -/
theorem false_of_antiAut (hnorm : ∀ μ : L, μ * σ' μ * σ' (σ' μ) ≠ 2)
    (ψ : Cyclic3 L σ' 2 → Cyclic3 L σ' 2) (hadd : ∀ a b, ψ (a + b) = ψ a + ψ b)
    (hmul : ∀ a b, ψ (a * b) = ψ b * ψ a) (hone : ψ 1 = 1) : False := by
  let ιL : L →+* Cyclic3 L σ' 2 := Cyclic3.ι
  have hzero : ψ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have h2 : ψ 0 + ψ 0 = ψ 0 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  have hsub : ∀ a b : Cyclic3 L σ' 2, ψ (a - b) = ψ a - ψ b := by
    intro a b
    have h := hadd (a - b) b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have htwo : ψ 2 = 2 := by
    have h := hadd 1 1
    rw [one_add_one_eq_two, hone, one_add_one_eq_two] at h
    exact h
  set τL : L := i τ156 with hτL
  set T : Cyclic3 L σ' 2 := ψ (ιL τL) with hT
  have hcubL : τL * τL * τL + τL * τL - 2 * τL - 1 = 0 := by
    rw [hτL, ← map_mul, ← map_mul, ← map_add, ← map_ofNat i 2, ← map_mul, ← map_sub, ← map_one i,
      ← map_sub, show τ156 * τ156 * τ156 + τ156 * τ156 - 2 * τ156 - 1 = 0 from by
        linear_combination τ156_cubic, map_zero]
  have hTcubic : T * (T * T) + T * T - T * 2 - 1 = 0 := by
    have h0 : ((ιL τL) * ιL τL * ιL τL + ιL τL * ιL τL - 2 * ιL τL - 1 : Cyclic3 L σ' 2) = 0 := by
      have hpush : ((ιL τL) * ιL τL * ιL τL + ιL τL * ιL τL - 2 * ιL τL - 1 : Cyclic3 L σ' 2)
          = ιL (τL * τL * τL + τL * τL - 2 * τL - 1) := by
        simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
      rw [hpush, hcubL, map_zero]
    have hψ : ψ ((ιL τL) * ιL τL * ιL τL + ιL τL * ιL τL - 2 * ιL τL - 1)
        = T * (T * T) + T * T - T * 2 - 1 := by
      simp only [hsub, hadd, hmul, hone, htwo, ← hT]
    rw [h0, hzero] at hψ
    exact hψ.symm
  have hστ : σ' τL = i (σ156 τ156) := hσ τ156
  have hσστ : σ' (σ' τL) = i (σ156 (σ156 τ156)) := by rw [hστ, hσ]
  have he1 : (ιL τL + ιL (σ' τL) + ιL (σ' (σ' τL)) : Cyclic3 L σ' 2) = -1 := by
    rw [← map_add, ← map_add, hσστ, hστ, hτL, ← map_add, ← map_add, σ156_esymm1, map_neg,
      map_one, map_neg, map_one]
  have he2 : (ιL (σ' τL) * ιL τL + ιL (σ' (σ' τL)) * ιL τL
      + ιL (σ' (σ' τL)) * ιL (σ' τL) : Cyclic3 L σ' 2) = -2 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, hσστ, hστ, hτL, ← map_mul,
      ← map_mul, ← map_mul, ← map_add, ← map_add, σ156_esymm2, map_neg, map_ofNat, map_neg,
      map_ofNat]
  have he3 : (ιL (σ' (σ' τL)) * ιL (σ' τL) * ιL τL : Cyclic3 L σ' 2) = 1 := by
    rw [← map_mul, ← map_mul, hσστ, hστ, hτL, ← map_mul, ← map_mul, σ156_esymm3, map_one,
      map_one]
  obtain ⟨r, hr0, hcase⟩ := exists_eigenvector_of_cubic T (ιL τL)
    (ιL (σ' τL)) (ιL (σ' (σ' τL))) (by
      rw [he1, he2, he3, show T * T * T - (-1 : Cyclic3 L σ' 2) * (T * T)
          + (-2 : Cyclic3 L σ' 2) * T - 1 = T * (T * T) + T * T - T * 2 - 1 from by
            noncomm_ring]
      exact hTcubic)
  obtain ⟨t, hgood, hr⟩ : ∃ t : L, (σ' t = t ^ 2 - 2 ∧ σ' t ≠ t ∧ σ' (σ' t) ≠ t) ∧
      r * T = (ιL t * r : Cyclic3 L σ' 2) := by
    rcases hcase with h | h | h
    · exact ⟨τL, root_map i hσ σ156Root_τ156, h⟩
    · refine ⟨σ' τL, ?_, h⟩
      rw [hστ]; exact root_map i hσ σ156Root_τ156.map
    · refine ⟨σ' (σ' τL), ?_, h⟩
      rw [hσστ]; exact root_map i hσ σ156Root_τ156.map.map
  obtain ⟨s, hrs, hsr⟩ : ∃ s : Cyclic3 L σ' 2, r * s = 1 ∧ s * r = 1 := by
    obtain ⟨Ru, hRu⟩ := Cyclic3.isUnit_of_ne_zero hnorm r hr0
    exact ⟨((Ru⁻¹ : (Cyclic3 L σ' 2)ˣ) : Cyclic3 L σ' 2),
      by rw [← hRu]; exact Ru.mul_inv, by rw [← hRu]; exact Ru.inv_mul⟩
  set χ : Cyclic3 L σ' 2 → Cyclic3 L σ' 2 := fun a => r * ψ a * s with hχ
  have hχmul : ∀ a b, χ (a * b) = χ b * χ a := by
    intro a b
    simp only [hχ, hmul]
    rw [show (r * ψ b * s) * (r * ψ a * s) = r * ψ b * (s * r) * ψ a * s from by noncomm_ring,
      hsr, mul_one]
    noncomm_ring
  have hχadd : ∀ a b, χ (a + b) = χ a + χ b := by
    intro a b; simp only [hχ, hadd]; noncomm_ring
  have hχone : χ 1 = 1 := by simp only [hχ, hone, mul_one]; exact hrs
  have hχtwo : χ 2 = 2 := by
    have h := hχadd 1 1
    rw [one_add_one_eq_two, hχone, one_add_one_eq_two] at h
    exact h
  have hχsub : ∀ a b : Cyclic3 L σ' 2, χ (a - b) = χ a - χ b := by
    intro a b
    have h := hχadd (a - b) b
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hχτ : χ (ιL τL) = (ιL t : Cyclic3 L σ' 2) := by
    simp only [hχ, ← hT]
    rw [hr, mul_assoc, hrs, mul_one]
  have hτroot : σ' τL = τL ^ 2 - 2 := (root_map i hσ σ156Root_τ156).1
  have hχστ : χ (ιL (σ' τL)) = (ιL (σ' t) : Cyclic3 L σ' 2) := by
    have hsplit : (ιL (σ' τL) : Cyclic3 L σ' 2) = ιL τL * ιL τL - 2 := by
      rw [← map_mul, show (2 : Cyclic3 L σ' 2) = ιL (2 : L) from (map_ofNat _ 2).symm,
        ← map_sub, ← pow_two, ← hτroot]
    rw [hsplit, hχsub, hχmul, hχτ, hχtwo, ← map_mul,
      show (2 : Cyclic3 L σ' 2) = ιL (2 : L) from (map_ofNat _ 2).symm, ← map_sub, ← pow_two,
      ← hgood.1]
  have hχu : χ (ιL (2 : L)) = (ιL (2 : L) : Cyclic3 L σ' 2) := by
    rw [show (ιL (2 : L) : Cyclic3 L σ' 2) = 2 from map_ofNat _ 2, hχtwo]
  obtain ⟨μ, hμ⟩ := Cyclic3.exists_norm_eq_of_antiAut (K := L) (σ := σ') (u := (2 : L))
    (fun h => two_ne_zero (i.injective (by rw [map_ofNat, h, map_zero]))) χ hχmul hgood.2.1 hgood.2.2 hχτ hχστ hχu
  exact hnorm μ hμ

end R_28

end DartLean
