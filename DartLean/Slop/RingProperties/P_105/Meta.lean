module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.ChainConditions.PolynomialUniform
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_105` ("uniform ring": `R` is nonzero and any two nonzero left ideals meet)

DART records no positive metaproperty for `PROP_000105` that this file needs to carry; the one
result below is a DART-unrecorded finding.
-/

/-- **`MP_8` for `P_105` (uniform)**: a full-idempotent corner of a left uniform ring is left
uniform.  DART-unrecorded (`METAPROP_000008` has no entry for `PROP_000105`).

Uniformity is a *purely lattice-theoretic* condition on `Ideal R` ("any two nonzero elements of the
lattice meet"), so it transports along the correspondence of `DartLean/Slop/Matrix/CornerMorita.lean`:
for a full idempotent, `spanIdeal he : K ↦ R·K` and `cornerIdeal he : N ↦ N ∩ eRe` are mutually
inverse lattice isomorphisms between `Ideal (eRe)` and the interval `[⊥, Re]` of `Ideal R`.  Only
two of their properties are used — `Corner.spanIdeal_ne_bot` (no fullness) and
`Corner.spanIdeal_inf` (fullness, via `spanIdeal_cornerIdeal`).  Nontriviality of `eRe` is the
usual `ne_zero_of_full`.

Contrast with DART's own records for this property: `METAPROP_000001` (Morita) and
`METAPROP_000002` (matrix rings) are both **false** — `Mₙ(R)` for `n ≥ 2` has the two column
ideals meeting in `⊥`, so uniformity never survives matrices.  With `MP_1 ↔ MP_2 ∧ MP_8` the
Morita failure is therefore entirely on the matrix leg, leaving `MP_8` free to hold: the same
true-corner/false-matrix split already recorded for `P_7` (Baer), `P_92` (continuous) and `P_98`
(simple socle). -/
@[dart_metaproperty]
theorem MP_8_P_105 : MP_8 P_105 := by
  dsimp [MP_8, P_105, RingProperty.left]
  intro R _ e he hfull hR
  obtain ⟨hnt, hR⟩ := hR
  have := hnt
  have he0 : e ≠ 0 := ne_zero_of_full hfull
  refine ⟨⟨⟨1, 0, fun hc => he0 (congrArg Subtype.val hc)⟩⟩, fun K K' hK hK' hcon => ?_⟩
  have hmeet := hR _ _ (Corner.spanIdeal_ne_bot he hK) (Corner.spanIdeal_ne_bot he hK')
  rw [← Corner.spanIdeal_inf he hfull, hcon, Corner.spanIdeal_bot] at hmeet
  exact hmeet rfl

/-! ## Polynomial rings (`MP_12`) — **TRUE**, see `MP_12_P_105` below -/

open Polynomial in
/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000105`).

`P_105` says `R` is a *uniform* left module over itself, i.e. has uniform dimension `1`, and
Shock, *Polynomial rings over finite dimensional rings*, Pacific J. Math. **42** (1972) 251–257,
**Proposition 2.4** says exactly that a uniform one-sided ideal `K`
stays uniform in `R[x]`: `K` uniform ⟺ `K[x]` uniform.  Taking `K = R` gives this metaproperty.
(Shock's Prop. 2.5/Thm 2.6 upgrade it to the full `dim R = dim R[x₁, x₂, …]`, which is what
`MP_12_P_85` uses.)

The proof is `Shock.isUniformSubmodule_top_polynomial` (`DartLean/Slop/ChainConditions/PolynomialUniform.lean`),
the left-handed mirror of Shock's argument. -/
@[dart_metaproperty]
theorem MP_12_P_105 : MP_12 P_105 := by
  dsimp [MP_12, P_105, RingProperty.left]
  rintro R _ ⟨hnt, h⟩
  have := hnt
  exact ⟨inferInstance, Shock.isUniformSubmodule_top_polynomial h⟩

end DartLean
