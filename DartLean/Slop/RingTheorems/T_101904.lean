module

public import DartLean.Slop.Injectivity.MininjectiveSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101904` — a left dual left mininjective ring is left simple-injective

**Statement** (`T_101904/LOG.yaml`, side codes `2:91 ∧ 2:179 ⟹ 2:107`).  `P_91.left` is only
used for the single left ideal `ker f`.

**Proof** (`MinInjSIHelpers.P_107_left_of_P_91_left`).  Let `f : I → R` have simple image and
`K = ker f`.  Since `K` is a left annihilator, an element `t ∈ I ∖ K` admits `y ∈ r(K)` with
`t y ≠ 0`.  Then `R t y` is a minimal left ideal (any nonzero `r t y` has `r t ∉ K`, so
`I = K + R r t` and `t y ∈ R r t y`), and `l(t y) ⊆ l(f t)`; left mininjectivity gives
`f t = t y d`, and `f = (· y d)` on `I = K + R t`. -/

variable {R : Type u} [Ring R]

/-- **T_101904** (`2:91 ∧ 2:179 ⟹ 2:107`): *a left dual ring that is left mininjective is left
simple-injective.* -/
@[dart_ring_theorem]
theorem T_101904 : P_91.left R ∧ P_179.left R → P_107.left R := fun ⟨h91, hmi⟩ =>
  MinInjSIHelpers.P_107_left_of_P_91_left h91 hmi

end DartLean
