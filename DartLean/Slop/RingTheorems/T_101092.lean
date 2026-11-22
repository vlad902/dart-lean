module

public import DartLean.Slop.RingTheorems.T_101092.VRingCountableExchange

@[expose] public section

universe u

namespace DartLean

/-! # `T_101092`

**Proof** (`DartLean/Slop/RingTheorems/T_101092/VRingCountableExchange.lean`).  Fisher–Snider reduction: an ideal `P`
maximal with `a` not regular modulo `P` is prime (full idempotence of V rings).  A prime countable
exchange V ring has finite uniform dimension (exchange puts nonzero idempotents in principal one-sided
ideals; primeness chains them as `fₙ₊₁ ∈ fₙ T` with `fₙ ∈ Cₙ T`; a simple quotient `T / M` with
`M ⊇ ⋃ T(1 - fₙ)` sees every `Cₙ`, contradicting
`MaxRingIND.exists_injective_set_of_baer` by counting).  Goldie + Michler–Villamayor
make it simple, a minimal left ideal `T g` exists, and Wedderburn–Artin gives semisimple, hence
regular.  This avoids Baccella 1988 (maximal quotient ring); it answers Davvaz–Nazemian–Srivastava
Question 2 (arXiv:1605.05009v1; not in the published version) for countable rings.

Citation: none.  No source for the countable case is known (cf. Michler–Villamayor 1973, Baccella 1980/1988,
Davvaz–Nazemian–Srivastava 2018, Medina-Bárcenas–Özcan 2018); this is the project's own proof.
-/

/-- exchange ∧ V ring (L) ∧ countable ⟹ von Neumann regular. -/
@[dart_ring_theorem]
theorem T_101092 {R : Type u} [Ring R] : P_47 R ∧ P_75.left R ∧ P_149 R → P_14 R :=
  fun ⟨hex, hV, hc⟩ => VRingCountableExchange.P_14_of_P_47_of_P_149_of_P_75_left hex hc hV

end DartLean
