module

public import DartLean.Slop.RingProperties.P_17.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000144`: "ring is fully prime ===> ring is prime".

`P_17` says every *proper* two-sided ideal `I` has prime quotient `R ⧸ I`. Taking `I = ⊥`
(proper as soon as `R` is nontrivial) and using `prime_quotient_iff`, the hypothesis says exactly
`a R b ⊆ ⊥ → a ∈ ⊥ ∨ b ∈ ⊥`, i.e. `R` itself is a prime ring.

The degenerate case `R = 0` is handled separately: there `⊥ = ⊤`, so `P_17` gives nothing, but
`P_9` holds vacuously since every element is `0`. (Note this repo's `P_9` is the plain elementwise
condition, with no nontriviality clause, so the implication is true for the zero ring as well.) -/
@[dart_ring_theorem]
theorem T_144 : P_17 R → P_9 R := by
  dsimp [P_17, P_9]
  intro h a b hab
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Or.inl (Subsingleton.elim _ _)
  · have hbot : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
      intro hc
      have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := hc ▸ TwoSidedIdeal.mem_top _
      -- membership in `⊥` is definitionally equality with `0`
      exact one_ne_zero (show (1 : R) = 0 from h1)
    -- `a * r * b ∈ ⊥` is definitionally `a * r * b = 0`
    exact (prime_quotient_iff (⊥ : TwoSidedIdeal R)).mp (h ⊥ hbot) a b fun r ↦ hab r

end DartLean
