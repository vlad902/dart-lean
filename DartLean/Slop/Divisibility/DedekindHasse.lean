module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

namespace DartLean

/-! # Dedekind–Hasse norms

A **Dedekind–Hasse norm** on an integral domain `R` is a function `N : R → ℤ`, nonnegative and
vanishing only at `0`, such that for all `a` and all `b ≠ 0` either `b ∣ a` or the ideal `(a, b)`
contains an element of strictly smaller nonzero norm:

  `∃ s t, 0 < N (s·a − t·b) < N b`.

A domain carrying such a norm is a principal ideal domain: in a nonzero ideal `I` pick `b ≠ 0` of
least norm; for `a ∈ I` the second alternative would put `s·a − t·b ∈ I` with smaller nonzero
norm.  This is the standard route to "`ℤ[(1+√−19)/2]` is a PID", the classical example of a
principal ideal domain that is not Euclidean. -/

/-- **A domain with a Dedekind–Hasse norm is a principal ideal ring.** -/
theorem isPrincipalIdealRing_of_dedekindHasse {R : Type*} [CommRing R] [IsDomain R]
    (N : R → ℤ) (hN0 : ∀ x : R, 0 ≤ N x) (hNz : ∀ x : R, N x = 0 ↔ x = 0)
    (hDH : ∀ a b : R, b ≠ 0 →
      b ∣ a ∨ ∃ s t : R, 0 < N (s * a - t * b) ∧ N (s * a - t * b) < N b) :
    IsPrincipalIdealRing R := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨0, by rw [hI]; simp⟩
  -- the nonzero elements of `I` have a least norm
  obtain ⟨b0, hb0I, hb0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hI (le_antisymm (fun x hx => ?_) bot_le)
    simpa using hc x hx
  set S : Set ℕ := {n : ℕ | ∃ x ∈ I, x ≠ 0 ∧ (N x).toNat = n} with hS
  have hSne : S.Nonempty := ⟨(N b0).toNat, b0, hb0I, hb0, rfl⟩
  obtain ⟨n, ⟨b, hbI, hbne, hbn⟩, hmin⟩ := wellFounded_lt.has_min S hSne
  refine ⟨b, ?_⟩
  refine le_antisymm ?_ ?_
  · intro a haI
    rcases hDH a b hbne with hdvd | ⟨s, t, hpos, hlt⟩
    · exact Ideal.mem_span_singleton.mpr hdvd
    · exfalso
      have hmem : s * a - t * b ∈ I := I.sub_mem (I.mul_mem_left s haI) (I.mul_mem_left t hbI)
      have hne : s * a - t * b ≠ 0 := fun h => by
        rw [h] at hpos
        rw [(hNz 0).mpr rfl] at hpos
        exact lt_irrefl 0 hpos
      refine hmin (N (s * a - t * b)).toNat ⟨_, hmem, hne, rfl⟩ ?_
      have hb0' := hN0 b
      have h1 : (N (s * a - t * b)).toNat < (N b).toNat := by omega
      rw [hbn] at h1
      exact h1
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hbI

end DartLean
