module

public import DartLean.Slop.Dimension.TrdegQuotient
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

/-! # Krull dimension is bounded by transcendence degree

For a field `k` and any commutative `k`-algebra `A` (no finiteness hypothesis),
`ringKrullDim A ≤ trdeg k A`: along a chain of primes `P₀ < ⋯ < Pₙ` the transcendence degree of
`A ⧸ Pᵢ` drops by at least one at each step (`TrdegQuotient.trdeg_quotient_add_one_le_of_lt`).
-/

namespace DartLean

open Algebra Cardinal

/-- **`dim A ≤ trdeg_k A`** for any commutative algebra `A` over a field `k`. -/
theorem ringKrullDim_le_of_trdeg_le {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (h : trdeg k A ≤ n) : ringKrullDim A ≤ n := by
  refine iSup_le fun p => ?_
  have key : ∀ (m : ℕ) (hm : m < p.length + 1),
      trdeg k (A ⧸ (p ⟨m, hm⟩).asIdeal) + m ≤ trdeg k A := by
    intro m
    induction m with
    | zero =>
      intro hm
      simpa using trdeg_le_of_surjective (Ideal.Quotient.mkₐ k (p ⟨0, hm⟩).asIdeal)
        Ideal.Quotient.mk_surjective
    | succ m ih =>
      intro hm
      have hlt : (p ⟨m, by omega⟩).asIdeal < (p ⟨m + 1, hm⟩).asIdeal :=
        p.step ⟨m, by omega⟩
      have h1 := TrdegQuotient.trdeg_quotient_add_one_le_of_lt (k := k) hlt
      have h2 := ih (by omega)
      calc trdeg k (A ⧸ (p ⟨m + 1, hm⟩).asIdeal) + ((m + 1 : ℕ) : Cardinal)
          = trdeg k (A ⧸ (p ⟨m + 1, hm⟩).asIdeal) + 1 + m := by push_cast; ring
        _ ≤ trdeg k (A ⧸ (p ⟨m, by omega⟩).asIdeal) + m := add_le_add_left h1 _
        _ ≤ trdeg k A := h2
  have hlen : ((p.length : ℕ) : Cardinal) ≤ n :=
    (le_add_self.trans (key p.length (Nat.lt_succ_self _))).trans h
  have : p.length ≤ n := by exact_mod_cast hlen
  exact_mod_cast this

end DartLean
