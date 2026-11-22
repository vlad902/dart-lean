module

public import DartLean.Slop.Socle.VRingCountableNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_101090`

**Proof** (`DartLean/Slop/Socle/VRingCountableNonsingular.lean`).  Let `0 ≠ z` lie in the singular ideal
of a countable one-sided V ring and take a simple `S` with `z S ≠ 0`; `S` is injective and countable.
A counting argument (`exists_injective_of_baer_chain`: a strictly growing chain of `S`-detected
annihilator ideals gives `Set ℕ ↪ S`) and `MaxRingIND.exists_injective_set_of_baer` give the
image `T` of `R` in `End(S)` ACC on
annihilators and finite uniform dimension, so `T` is prime Goldie and the image of `Z` contains a
regular element `z̄₀`.  Then `z₀ = u z₀` (`u ∈ Z`, full idempotence) and `1 - u` kills `S` while
`l(1 - u) = 0`, so Michler–Villamayor Lemma 2.3(a) makes `1` kill `S`: contradiction.

Citation: none.  No source for the countable case is known (cf. Michler–Villamayor 1973, Baccella 1980/1988,
Davvaz–Nazemian–Srivastava 2018, Medina-Bárcenas–Özcan 2018); this is the project's own proof.
-/

/-- countable ∧ V ring (L) ⟹ nonsingular (L). -/
@[dart_ring_theorem]
theorem T_101090 {R : Type u} [Ring R] : P_75.left R ∧ P_149 R → P_73.left R :=
  fun ⟨hV, hc⟩ => VRingCountableNonsingular.P_73_left_of_P_75_left_of_P_149 hV hc

end DartLean
