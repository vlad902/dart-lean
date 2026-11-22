module

public import DartLean.Slop.Rings.R_154.P_104
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

/-! # The socle of `R_154`

Minimal left ideal `socleIdeal = R(0,1/(2−i))`, `isAtom_socleIdeal`, `socleIdeal_inf_ne_bot` (meets
every nonzero left ideal).
-/

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox

namespace R_154

/-- In `V₁`: if `a · (1/π) ∉ V₁` then `a` is a unit of `V₁`. -/
theorem inv_mem_V₁_of_mul_invPi_notMem {a : ℂ} (ha : a ∈ V₁) (h : a * invPi_154 ∉ V₁) :
    a⁻¹ ∈ V₁ := by
  obtain ⟨c, b, hb, hab⟩ := ha
  by_cases hc : piGauss ∣ c
  · exfalso
    obtain ⟨c', rfl⟩ := hc
    refine h ⟨c', b, hb, ?_⟩
    have hpi := piGauss_ne_zero_C
    rw [GaussianInt.toComplex_mul] at hab
    rw [invPi_154]
    field_simp
    linear_combination hab
  · have ha0 : a ≠ 0 := by
      rintro rfl
      have h0 : (c : ℂ) = 0 := by rw [← hab, zero_mul]
      exact hc (GaussianInt.toComplex_eq_zero.mp h0 ▸ dvd_zero _)
    refine ⟨b, c, hc, ?_⟩
    rw [← hab]
    field_simp

/-- The minimal left ideal `S = R·(0, 1/π)`. -/
noncomputable def socleIdeal : Ideal R_154 := Ideal.span {u_154}

theorem socleIdeal_le_Mideal : socleIdeal ≤ Mideal :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr u_154_mem_Mideal)

/-- Every nonzero element of `S` generates `S`. -/
theorem socleIdeal_le_span {z : R_154} (hz : z ∈ socleIdeal) (hz0 : z ≠ 0) :
    socleIdeal ≤ Ideal.span {z} := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨ρ, rfl⟩ := mk_surjective r
  have hu : u_154 = mk u_154Sub := rfl
  rw [hu, ← map_mul] at hz0 ⊢
  have hαu : alpha u_154Sub = 0 := elem_apply_11 _ _
  have hvu : vee u_154Sub = invPi_154 := elem_apply_01 _ _
  have hαx : alpha (ρ * u_154Sub) = 0 := by rw [alpha_mul, hαu, mul_zero]
  have hvx : vee (ρ * u_154Sub) = (starRingEnd ℂ) (alpha ρ) * invPi_154 := by
    rw [vee_mul, hαu, hvu, mul_zero, add_zero]
  have hnot : (starRingEnd ℂ) (alpha ρ) * invPi_154 ∉ V₁ := by
    intro hmem
    exact hz0 (mk_eq_zero_iff.mpr ⟨hαx, hvx ▸ hmem⟩)
  have hinv := inv_mem_V₁_of_mul_invPi_notMem (Vcap_le_V₁ (conj_mem_Vcap (alpha_mem ρ))) hnot
  rw [socleIdeal, Ideal.span_le, Set.singleton_subset_iff]
  refine mem_span_of_div_mem_V₁ hαx hαu ?_ ?_
  · rw [hvx]; intro h0; exact hnot (h0 ▸ V₁.zero_mem)
  · rw [hvx, hvu, mul_inv, ← mul_assoc, mul_comm invPi_154, mul_assoc,
      mul_inv_cancel₀ (show invPi_154 ≠ 0 from inv_ne_zero piGauss_ne_zero_C), mul_one]
    exact hinv

theorem isAtom_socleIdeal : IsAtom socleIdeal := by
  refine ⟨fun h => u_154_ne_zero ?_, fun L hL => ?_⟩
  · have : u_154 ∈ socleIdeal := Ideal.mem_span_singleton_self _
    rw [h] at this
    exact (Submodule.mem_bot _).mp this
  · by_contra hne
    obtain ⟨z, hzL, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have := socleIdeal_le_span (hL.le hzL) hz0
    exact hL.ne (le_antisymm hL.le (this.trans (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr hzL))))

/-- Every nonzero left ideal of `R_154` contains `S`, or is contained in it. -/
theorem socleIdeal_inf_ne_bot {K : Ideal R_154} (hK : K ≠ ⊥) : socleIdeal ⊓ K ≠ ⊥ := by
  rcases le_Mideal_or_Mideal_le K with hKM | hMK
  · rcases le_or_le_of_le_Mideal socleIdeal_le_Mideal hKM with h | h
    · rw [inf_eq_left.mpr h]; exact isAtom_socleIdeal.1
    · rw [inf_eq_right.mpr h]; exact hK
  · rw [inf_eq_left.mpr (socleIdeal_le_Mideal.trans hMK)]; exact isAtom_socleIdeal.1

end R_154

end DartLean
