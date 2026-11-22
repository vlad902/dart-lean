module

public import DartLean.Slop.RingProperties.P_51.Def

/-! # PI along surjections and injections

P_51: surjections/injections. `P_51_of_surjective`, `P_51_of_injective` (MP_3/MP_4).
-/

@[expose] public section

universe u

namespace DartLean

namespace P51

/-- **A homomorphic image of a PI ring is a PI ring.**  The *same* witness polynomial works: lift
the tuple along the surjection and use `evalPI_map`.

This is `MP_4_P_51` with the quotient replaced by an arbitrary surjective ring hom, which is what
one needs when the surjection is not presented as a quotient by a `TwoSidedIdeal` (e.g. the counit
`R_93 ⊗_ℚ R_93 ↠ R_93` of `RING_000142`). -/
theorem P_51_of_surjective {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_51 R) : P_51 S := by
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => ?_⟩
  choose r' hr' using fun i => hf (r i)
  have hr : r = fun i => f (r' i) := funext fun i => (hr' i).symm
  rw [hr, ← evalPI_map f, hid, map_zero]

/-- Contrapositive form: a ring with a non-PI homomorphic image is not PI. -/
theorem not_P_51_of_surjective {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : ¬ P_51 S) : ¬ P_51 R :=
  fun hR => h (P_51_of_surjective f hf hR)

end P51

end DartLean
