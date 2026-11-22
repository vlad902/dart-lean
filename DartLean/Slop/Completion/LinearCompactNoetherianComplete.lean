module

public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.Slop.RingTheorems.T_396
public import Mathlib.RingTheory.Filtration

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # A linearly compact Noetherian local ring is complete (hence Henselian)

Linear compactness solves the system `x ≡ fₙ (mod 𝔪ⁿ)` for any `𝔪`-adic Cauchy sequence
`(fₙ)` (each finite subsystem is solved by `f_N` for `N` the largest index), so the ring is
`𝔪`-adically precomplete; a Noetherian local ring is `𝔪`-adically separated (Krull's
intersection theorem).  So it is complete local (`P_143`) and therefore Henselian (`T_396`).
Converse of `isLinearlyCompact_of_isAdicComplete` (`LinearCompactComplete.lean`). -/

/-- **Linearly compact + Noetherian local ⟹ `𝔪`-adically complete.** -/
theorem isAdicComplete_of_isLinearlyCompact {S : Type u} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (h : IsLinearlyCompact S S) : IsAdicComplete (maximalIdeal S) S where
  haus' x hx := by
    have hmem : x ∈ ⨅ i, maximalIdeal S ^ i := Submodule.mem_iInf _ |>.mpr fun n => by
      have := hx n
      rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top] at this
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at hmem
    exact hmem
  prec' f hf := by
    obtain ⟨L, hL⟩ := h.system (ι := ℕ) (fun n => maximalIdeal S ^ n) f fun s => by
      refine ⟨f (s.sup id), fun i hi => ?_⟩
      have := hf (Finset.le_sup (f := id) hi)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
      have := neg_mem this
      rwa [neg_sub] at this
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have := neg_mem (hL n)
    rwa [neg_sub] at this

/-- **A linearly compact Noetherian local ring is Henselian.** -/
theorem henselianLocalRing_of_isLinearlyCompact {S : Type u} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (h : IsLinearlyCompact S S) : HenselianLocalRing S := by
  have := isAdicComplete_of_isLinearlyCompact h
  obtain ⟨_, hS⟩ := T_396 (P_143_of_isAdicComplete S)
  exact hS

end DartLean
