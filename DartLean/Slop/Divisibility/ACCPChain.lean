module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

universe u

namespace DartLean

/-! # Refuting ACC on principal ideals from a divisibility chain

DART's `PROP_000088` ("ACC principal") is formalized as
`WellFoundedGT {I : Ideal R // I.IsPrincipal}` (`DartLean/Slop/RingProperties/P_88/Def.lean`).
The standard way a concrete ring fails it is an infinite strictly ascending chain of *principal*
ideals, i.e. a sequence `a 0, a 1, …` with `a (n+1) ∣ a n` but `a n ∤ a (n+1)` — the shape of
DART's own reasons, e.g. `(x) ⊊ (x/2) ⊊ (x/4) ⊊ ⋯` in `ℤ + xℚ[x]` (`RING_000036`).

This file packages that reduction once. -/

/-- **ACCP refuter.**  A commutative ring carrying a sequence `a : ℕ → R` with `a (n+1) ∣ a n` and
`a n ∤ a (n+1)` for every `n` fails the ascending chain condition on principal ideals: the spans
`span {a n}` form a strictly increasing `ℕ`-chain in `{I : Ideal R // I.IsPrincipal}`. -/
theorem not_wellFoundedGT_isPrincipal_of_dvd_chain {R : Type u} [CommRing R] (a : ℕ → R)
    (hdvd : ∀ n, a (n + 1) ∣ a n) (hne : ∀ n, ¬ a n ∣ a (n + 1)) :
    ¬ WellFoundedGT {I : Ideal R // Submodule.IsPrincipal I} := by
  intro h
  set c : ℕ →o {I : Ideal R // Submodule.IsPrincipal I} :=
    ⟨fun n => ⟨Ideal.span {a n}, ⟨⟨a n, rfl⟩⟩⟩,
      monotone_nat_of_le_succ fun n =>
        Ideal.span_singleton_le_span_singleton.mpr (hdvd n)⟩ with hc
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition c
  have heq : Ideal.span {a N} = Ideal.span {a (N + 1)} :=
    congrArg Subtype.val (hN (N + 1) (Nat.le_succ N))
  refine hne N ?_
  rw [← Ideal.span_singleton_le_span_singleton, ← heq]

/-- **One-sided ACCP refuter, valid in a noncommutative ring.**  A sequence `a : ℕ → R` with
`a n ∈ R · a (n+1)` but `a (n+1) ∉ R · a n` makes the *left* ideals `span {a n}` a strictly
increasing `ℕ`-chain of principal ideals, so `PROP_000088` fails on the left.

This is the noncommutative companion of `not_wellFoundedGT_isPrincipal_of_dvd_chain` above, which
is stated with `∣` and therefore only available for `CommRing`. -/
theorem not_wellFoundedGT_isPrincipal_of_span_chain {R : Type u} [Ring R] (a : ℕ → R)
    (hle : ∀ n, a n ∈ Ideal.span ({a (n + 1)} : Set R))
    (hnot : ∀ n, a (n + 1) ∉ Ideal.span ({a n} : Set R)) :
    ¬ WellFoundedGT {I : Ideal R // Submodule.IsPrincipal I} := by
  intro h
  set c : ℕ →o {I : Ideal R // Submodule.IsPrincipal I} :=
    ⟨fun n => ⟨Ideal.span {a n}, ⟨⟨a n, rfl⟩⟩⟩,
      monotone_nat_of_le_succ fun n => by
        simpa [Ideal.span_le] using hle n⟩ with hc
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition c
  have heq : Ideal.span ({a N} : Set R) = Ideal.span ({a (N + 1)} : Set R) :=
    congrArg Subtype.val (hN (N + 1) (Nat.le_succ N))
  exact hnot N (heq ▸ Ideal.subset_span (Set.mem_singleton _))

end DartLean
