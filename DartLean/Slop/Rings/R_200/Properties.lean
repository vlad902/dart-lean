module

public import DartLean.Slop.Rings.R_200.Involution
public import DartLean.Slop.Fields.ArtinSchreierInvolution

@[expose] public section

/-! # `R_200`: ring-property facts

Proofs of `P_m` facts about `R_200` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000200` is involutive

The anti-automorphism making `R_200` self-opposite (`PROP_000162`) becomes an involution once
the coefficient twist is semilinear over an involution `s` of `K = prm.F` inverting the roots
of unity (`P_163_R_200_of_conj`). Such an `s` exists by
Artin–Schreier: `K = F(i)` with `F` real closed, and `s` is complex conjugation
(`ArtinSchreier.exists_ringEquiv_involutive_inv`).
-/



@[dart_ring_property]
theorem P_163_R_200 (prm : R_200.Param) : P_163 (R_200 prm) := by
  obtain ⟨s, hs, hζ⟩ := ArtinSchreier.exists_ringEquiv_involutive_inv prm.F
  exact P_163_R_200_of_conj prm s hs hζ

end

end DartLean
