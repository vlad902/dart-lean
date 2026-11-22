module

public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section

namespace DartLean

universe u

/-! # Units of Goodearl–Bergman's `R = R₁ ∩ R₂` have `ψ` of valuation `0`

If `u ∈ R₁` (so `u T ⊆ T`) has a left inverse `w ∈ R₂` (`w u = 1`), then `ψ(w) ∉ tT`.  Indeed, if
`ψ(w) = b ∈ tT` and `w = b` on `tᴹT`, then for `N > M` the map
`(c₀, …, c_{N-1}) ↦ (first `N - 1` coefficients of u(Σ cⱼ tʲ))` is injective: if they vanish then
`u p ∈ t^{N-1}T`, so `p = w(u p) = b · u p ∈ tᴺT`, i.e. `p = 0`.  That is an injection
`Fᴺ ↪ F^{N-1}`.

Consequently (`psi_inv_ne_tinv_sub`) no unit `u` of `R` has `ψ(u) = t⁻¹ - c` for `c ∈ F`: then
`ψ(u⁻¹) = (t⁻¹ - c)⁻¹ = t + c t ψ(u⁻¹) ∈ tT`. -/

namespace GoodearlBergman

variable {F : Type u} [Field F]

/-- **A left inverse in `R₂` of an element of `R₁` has `ψ ∉ tT`.** -/
theorem psi_not_mem_Tge_one {u w : E F} (hu : u ∈ R1 F) (hw : IsR2 w) (hwu : w * u = 1) :
    psi w ∉ Tge F 1 := by
  intro hb
  obtain ⟨M, -, hwM, -⟩ := exists_isR2At_psi hw
  set N : ℕ := (max 1 (M + 1)).toNat with hN
  have hN1 : 1 ≤ N := by omega
  have hNM : M ≤ (N : ℤ) - 1 := by omega
  let P : (Fin N → F) →ₗ[F] K F :=
    Fintype.linearCombination F (fun j : Fin N => (HahnSeries.single (j : ℤ) (1 : F) : K F))
  let Φ : (Fin N → F) →ₗ[F] (Fin (N - 1) → F) :=
    (LinearMap.pi fun i : Fin (N - 1) => HahnSeries.coeff.linearMap (R := F) (i : ℤ)) ∘ₗ
      u ∘ₗ P
  have hPcoeff : ∀ (c : Fin N → F) (j : ℤ), (P c).coeff j =
      ∑ k : Fin N, if j = (k : ℤ) then c k else 0 := by
    intro c j
    simp only [P, Fintype.linearCombination_apply, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      HahnSeries.coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hPT : ∀ c, P c ∈ Tge F 0 := by
    intro c j hj
    rw [hPcoeff]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h
    · omega
    · rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hup : u (P c) ∈ Tge F ((N : ℤ) - 1) := by
      intro i hi
      by_cases hi0 : i < 0
      · exact hu.2 _ (hPT c) i hi0
      · have := congrFun hc ⟨i.toNat, by omega⟩
        simpa [Φ, show ((i.toNat : ℕ) : ℤ) = i by omega] using this
    have hp : P c = psi w * u (P c) := by
      rw [← hwM _ (Tge_antitone hNM hup)]
      change P c = (w * u) (P c)
      rw [hwu]; rfl
    have hpN : P c ∈ Tge F N := by
      rw [hp]
      have := mul_mem_Tge hb hup
      rwa [show (1 : ℤ) + ((N : ℤ) - 1) = N by ring] at this
    funext k
    have h1 := hpN (k : ℤ) (by exact_mod_cast k.isLt)
    rw [hPcoeff, Finset.sum_eq_single k] at h1
    · simpa using h1
    · intro k' _ hk'
      split_ifs with h
      · exact absurd (Fin.ext (by exact_mod_cast h.symm)) hk'
      · rfl
    · simp
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at this
  omega

/-- **No unit of `R` has `ψ = t⁻¹ - c`.** -/
theorem psi_ne_tinv_sub {u w : E F} (hu : u ∈ Rsub F) (hw : w ∈ Rsub F) (huw : u * w = 1)
    (hwu : w * u = 1) (c : F) : psi u ≠ tinv F - HahnSeries.single 0 c := by
  intro hpsi
  have hab : psi u * psi w = 1 := by
    have := congrArg (psiR F) (show (⟨u, hu⟩ : Rsub F) * ⟨w, hw⟩ = 1 from Subtype.ext huw)
    rwa [map_mul, map_one] at this
  set b := psi w with hbdef
  -- `b = t + c t b`
  have hrec : b = t F + HahnSeries.single 1 c * b := by
    have h1 := congrArg (t F * ·) hab
    simp only [mul_one] at h1
    rw [hpsi, ← mul_assoc, mul_sub, t_mul_tinv] at h1
    have ht : t F * HahnSeries.single 0 c = HahnSeries.single 1 c := by
      rw [t, HahnSeries.single_mul_single, add_zero, one_mul]
    rw [ht, sub_mul, one_mul] at h1
    rw [← h1]; ring
  have hc1 : (HahnSeries.single 1 c : K F) ∈ Tge F 1 := by
    intro i hi
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  have ht1 : t F ∈ Tge F 1 := single_mem_Tge 1
  obtain ⟨k₀, hk₀⟩ := exists_mem_Tge b
  have hstep : ∀ k : ℤ, k ≤ 0 → b ∈ Tge F k → b ∈ Tge F (k + 1) := by
    intro k hk hbk
    rw [hrec]
    refine Submodule.add_mem _ (Tge_antitone (by omega) ht1) ?_
    have := mul_mem_Tge hc1 hbk
    rwa [add_comm] at this
  have hb1 : b ∈ Tge F 1 := by
    have key : ∀ k : ℤ, min k₀ 1 ≤ k → k ≤ 1 → b ∈ Tge F k := by
      intro k hk
      induction k, hk using Int.leInduction with
      | base => intro _; exact Tge_antitone (min_le_left _ _) hk₀
      | succ k hk ih => intro hk1; exact hstep k (by omega) (ih (by omega))
    exact key 1 (min_le_right _ _) le_rfl
  exact psi_not_mem_Tge_one hu.1 hw.2 hwu hb1

end GoodearlBergman

end DartLean
