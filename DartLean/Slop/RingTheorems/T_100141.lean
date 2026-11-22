module

public import DartLean.Slop.RingTheorems.T_100016
public import DartLean.Slop.RingTheorems.T_89

@[expose] public section

universe u

namespace DartLean

/-! # `T_100141` — a directly irreducible regular ring is right continuous iff right self-injective

**Citation** (`T_100141/CITE.yaml`): K. R. Goodearl, *Von Neumann Regular Rings*, Pitman (1979),
Corollary 13.20, p. 169: an indecomposable regular ring is right continuous iff right
self-injective.

**Statement vs entry.**  Same as the entry; the left-handed mirror `T_100141_left` is proved too
(so `symmetric: true` in `LOG.yaml`).  The forward direction only uses the CS half of `P_92`
(`P_80_left_of_isCSRing`), but that strengthening is already derivable in DaRT (T_100077: regular ∧
CS ⟹ continuous), so it is not recorded as a row.

Proof: if `R` is semisimple every module is injective; otherwise
`injective_of_isCSRing_of_directlyIrreducible` (`T_100016`).  Conversely self-injective ⟹
continuous is `T_89`. -/

variable {R : Type u} [Ring R]

/-- Regular ∧ directly irreducible ∧ left CS ⟹ left self-injective. -/
theorem P_80_left_of_isCSRing (hreg : P_14 R) (hirr : P_38 R) (hcs : IsCSRing R) :
    P_80.left R := by
  by_cases hss : IsSemisimpleRing R
  · exact Module.injective_of_isSemisimpleRing R R
  · exact injective_of_isCSRing_of_directlyIrreducible hreg hcs hirr hss

/-- Left-handed form of **T_100141**. -/
theorem T_100141_left (hreg : P_14 R) (hirr : P_38 R) : P_92.left R ↔ P_80.left R :=
  ⟨fun h => P_80_left_of_isCSRing hreg hirr h.1, T_89⟩

/-- **T_100141** (DaRT `variety: 1`, given `PROP_000014 ∧ PROP_000038`): *for a directly irreducible
von Neumann regular ring, right continuous ⟺ right self-injective*. -/
@[dart_ring_theorem]
theorem T_100141 :
    P_14 R ∧ P_38 R ∧ P_92.right R ↔ P_14 R ∧ P_38 R ∧ P_80.right R :=
  and_congr_right_iff.mpr fun hreg => and_congr_right_iff.mpr fun hirr => T_100141_left (R := Rᵐᵒᵖ) (P_14.symmetric hreg) (P_38.symmetric hirr)

end DartLean
