module

public import DartLean.Slop.RingProperties.P_88.Def

/-! # Failure of ACC on principal ideals

`not_P_88_of_strict_chain`: a strictly ascending chain of principal left ideals
`A x₀ ⊂ A x₁ ⊂ ⋯` shows that `P_88` fails.
-/

@[expose] public section

namespace DartLean

/-- A strictly ascending chain of principal left ideals `A x₀ ⊂ A x₁ ⊂ ⋯` rules out ACC on
principal ideals. -/
theorem not_P_88_of_strict_chain {A : Type*} [Ring A] (x : ℕ → A)
    (h1 : ∀ n, x n ∈ Ideal.span {x (n + 1)}) (h2 : ∀ n, x (n + 1) ∉ Ideal.span {x n}) :
    ¬ P_88.toPred A := by
  intro h
  have hw : WellFoundedGT {I : Ideal A // I.IsPrincipal} := h
  let f : ℕ →o {I : Ideal A // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {x n}, ⟨x n, rfl⟩⟩, fun m n hmn => by
      have : ∀ k, Ideal.span {x k} ≤ Ideal.span {x (k + 1)} := fun k =>
        (Ideal.span_singleton_le_iff_mem _).mpr (h1 k)
      exact monotone_nat_of_le_succ this hmn⟩
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hw f
  have h4 : Ideal.span {x (n + 1)} ≤ Ideal.span {x n} :=
    (congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))).ge
  exact h2 n (h4 (Ideal.mem_span_singleton_self _))

end DartLean
