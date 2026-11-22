module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_178.Def
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Matrix.CornerMorita
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_178` (subdirectly irreducible)

DART records `PROP_000178` as having exactly the metaproperty of matrix-stability (`MP_2`): no
`MP_1` (Morita invariance) is recorded, so `MP_2` is proved directly here from
`TwoSidedIdeal.orderIsoMatrix : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R)`
(`Mathlib.LinearAlgebra.Matrix.Ideal`), rather than via the usual `MP_2_of_MP_1` bridge. -/

/-- **Matrix rings.** The monolith (unique minimal nonzero two-sided ideal) of `R` transports along
the order isomorphism `TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R)` to the monolith of
`Matrix n n R`: the isomorphism preserves `⊥` (hence nonzero-ness) and is monotone in both
directions (hence minimality). Same pattern as `P_178`'s own `well_defined`/`symmetric` proofs,
transported along `TwoSidedIdeal.orderIsoMatrix` instead of a ring isomorphism/`opOrderIso`. -/
@[dart_metaproperty]
theorem MP_2_P_178 : MP_2 P_178 := by
  dsimp [MP_2, P_178]
  intro R _ n hn h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  classical
  obtain ⟨I, hI, hmin⟩ := h
  have e := TwoSidedIdeal.orderIsoMatrix (R := R) (n := Fin n)
  refine ⟨e I, fun hc ↦ hI ?_, fun J hJ ↦ ?_⟩
  · rw [← e.symm_apply_apply I, hc, e.symm.map_bot]
  · have hJ' : e.symm J ≠ ⊥ := fun hc ↦ hJ (by rw [← e.apply_symm_apply J, hc, e.map_bot])
    have hle := e.monotone (hmin _ hJ')
    rwa [e.apply_symm_apply] at hle

/-! ## Full corners (`MP_8`)

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000178`).**

`P_178` is phrased entirely in the lattice `TwoSidedIdeal R` ("there is a least nonzero
two-sided ideal", the *monolith*), so it is decided by **engine (8)**, the two-sided ideal
correspondence across a full corner: `Corner.twoSidedOrderIso he hfull : TwoSidedIdeal (eRe) ≃o
TwoSidedIdeal R` (`DartLean/Slop/RingProperties/P_34/Meta.lean`, `push J = {x | ∀ r s,
e r x s e ∈ J}` and `cornerOf I = I ∩ eRe`).  An order isomorphism preserves `⊥` and all
inequalities, so it carries a monolith to a monolith in both directions; the proof is six lines
and uses nothing about `R` beyond that.

Fullness is genuinely needed — but *only* to exclude `e = 0`, and only through
`Corner.push_cornerOf`: the unrestricted `MP_7` fails for `P_178` at `e = 0`, whose corner is the
zero ring.

Classical background: subdirect irreducibility is a lattice-theoretic condition on the congruence
lattice, and for rings the congruence lattice is `TwoSidedIdeal`; that Morita-equivalent rings
have isomorphic two-sided ideal lattices is Anderson–Fuller, *Rings and Categories of Modules*,
GTM **13**, §21 (Prop. 21.11).  Note DART already records `MP_2` **true** here (proved above as
`MP_2_P_178`), so with `MP_8` in hand `MP_1 ↔ MP_2 ∧ MP_8` yields **`MP_1` (Morita invariance) as
well** — see `MP_1_of_MP_2_and_MP_8`. -/

/-- **`MP_8` for `PROP_000178` (subdirectly irreducible)** — DART-unrecorded.
The monolith transports along the two-sided ideal lattice isomorphism
`Corner.twoSidedOrderIso`. -/
@[dart_metaproperty]
theorem MP_8_P_178 : MP_8 P_178 := by
  dsimp [MP_8, P_178, RingProperty.left]
  intro R _ e he hfull h
  obtain ⟨I, hI, hmin⟩ := h
  set f := Corner.twoSidedOrderIso he hfull with hf
  refine ⟨f.symm I, fun hc => hI ?_, fun J hJ => ?_⟩
  · have hc' := congrArg f hc
    rwa [f.apply_symm_apply, f.map_bot] at hc'
  · have hJ' : f J ≠ ⊥ := fun hc => hJ (by
      have hc' := congrArg f.symm hc
      rwa [f.symm_apply_apply, f.symm.map_bot] at hc')
    have hle := f.symm.monotone (hmin _ hJ')
    rwa [f.symm_apply_apply] at hle

/-- **`MP_1` (Morita invariance) for `PROP_000178`** — a free consequence of DART's own recorded
`MP_2` together with the new `MP_8_P_178`, via `MP_1 ↔ MP_2 ∧ MP_8`.  DART records nothing for
`METAPROP_000001`/`PROP_000178`. -/
@[dart_metaproperty]
theorem MP_1_P_178 : MP_1 P_178 := MP_1_of_MP_2_and_MP_8 MP_2_P_178 MP_8_P_178

end DartLean
