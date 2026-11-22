module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesIdempotent
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_38` ("directly irreducible": only trivial central idempotents)

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000008`, `METAPROP_000009` or `METAPROP_000010` for `PROP_000038`; the declarations
below are *suggestions* for DART rather than
corrections of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000038`).

An idempotent of `Z(R)` is in particular an idempotent of `R` that is central *in `R`* — that is
exactly the shape of `P_38`'s hypothesis — so direct irreducibility of `R` forces it to `0` or `1`
in `R`, hence (by injectivity of the coercion) in `Z(R)`.  Note the centrality side condition in
`P_38`'s statement is free here in both directions: it is automatic inside the commutative ring
`Z(R)`, and it is exactly membership in `Subring.center R` on the way out. -/
@[dart_metaproperty]
theorem MP_10_P_38 : MP_10 P_38 := by
  dsimp [MP_10, P_38, RingProperty.left]
  intro R _ h e he _
  have he' : IsIdempotentElem (e : R) := by
    have := congrArg Subtype.val he.eq
    simpa [IsIdempotentElem] using this
  have hc : ∀ x : R, (e : R) * x = x * (e : R) := fun x ↦
    (Subring.mem_center_iff.mp e.property x).symm
  rcases h (e : R) he' hc with h0 | h1
  · exact .inl (Subtype.ext (by simpa using h0))
  · exact .inr (Subtype.ext (by simpa using h1))

/-! ## `MP_8`: a full-idempotent corner of a directly irreducible ring is directly irreducible

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000038`).**

This is an immediate corollary of the **new** `Corner.centerEquiv` in
`DartLean/Slop/Matrix/CornerMorita.lean`: for a full idempotent, right multiplication by `e` is a ring
isomorphism `Z(R) ≃+* Z(eRe)`, with inverse `c ↦ ∑ᵢ aᵢ c bᵢ` read off a fullness witness
`1 = ∑ᵢ aᵢ e bᵢ`. A ring isomorphism carries idempotents to idempotents both ways, and `0`/`1` to
`0`/`1`, so "the center has only trivial idempotents" transports.

Classical content: Morita equivalent rings have isomorphic centers (Lam, *Lectures on Modules and
Rings*, GTM 189, (18.42); Anderson–Fuller, GTM 13, §21), hence direct irreducibility — a purely
central-idempotent condition — is Morita invariant.

**`Corner.centerEquiv` is dual-use**: it makes `MP_8` free for *any* property that is really a
property of the center, and it is the natural bridge for a future `MP_10` investigation of the
corner column. -/

/-- **`MP_8` for `PROP_000038` (directly irreducible)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_38 : MP_8 P_38 := by
  dsimp [MP_8, P_38, RingProperty.left]
  intro R _ e he hfull h f hf hfc
  -- `f` is a central idempotent of `eRe`; pull it back along `Z(R) ≃ Z(eRe)`
  have hfmem : f ∈ Subring.center he.Corner :=
    Subring.mem_center_iff.2 fun g => (hfc g).symm
  obtain ⟨z, hz⟩ := Corner.centerHom_surjective he hfull ⟨f, hfmem⟩
  have hzf : z.val * e = f.val := congrArg (fun w : Subring.center he.Corner => (w.val).val) hz
  -- `z` is idempotent, because `centerHom` is an injective ring hom and `f` is
  have hzz : z * z = z := by
    refine Corner.centerHom_injective he hfull ?_
    rw [map_mul, hz]
    exact Subtype.ext hf.eq
  have hzidem : IsIdempotentElem z.val := congrArg (fun w : Subring.center R => w.val) hzz
  have hzcen : ∀ x : R, z.val * x = x * z.val := fun x =>
    (Subring.mem_center_iff.1 z.property x).symm
  rcases h z.val hzidem hzcen with h0 | h1
  · refine Or.inl (Subtype.ext ?_)
    change f.val = 0
    rw [← hzf, h0, zero_mul]
  · refine Or.inr (Subtype.ext ?_)
    change f.val = e
    rw [← hzf, h1, one_mul]

/-! ### Matrix rings (`MP_2`) and Morita invariance (`MP_1`) — **TRUE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000038`). -/

/-- **`Mₙ(R)` is directly irreducible whenever `R` is.**

The whole content is that the centre of a matrix ring consists of the scalar matrices:
`Z(Mₙ(R)) = scalar n '' Z(R)` (`Matrix.center_eq_scalar_image`).  So a central idempotent `E` of
`Mₙ(R)` is `scalar n c` for some central `c ∈ R`; `Matrix.scalar` is an injective ring hom once
`Fin n` is nonempty, so `E * E = E` forces `c * c = c`, and `P_38 R` gives `c = 0 ∨ c = 1`, hence
`E = 0 ∨ E = 1`.

Classical content: direct irreducibility is a property of the centre alone, and Morita equivalent
rings have isomorphic centres (Lam, *Lectures on Modules and Rings*, GTM 189, (18.42)) — the same
observation that made `MP_8_P_38` free from `Corner.centerEquiv` above. -/
@[dart_metaproperty]
theorem MP_2_P_38 : MP_2 P_38 := by
  dsimp [MP_2, P_38, RingProperty.left]
  intro R _ n hn h E hE hEc
  have hi : Fin n := ⟨0, hn⟩
  -- `Matrix.scalar` is injective because `Fin n` is nonempty.
  have hinj : ∀ a b : R, (Matrix.scalar (Fin n) a : Matrix (Fin n) (Fin n) R)
      = Matrix.scalar (Fin n) b → a = b := by
    intro a b hab
    have := congrFun (congrFun hab hi) hi
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply_eq] using this
  -- `E` is central, hence a scalar matrix `scalar n c` with `c` central in `R`.
  have hmem : E ∈ Set.center (Matrix (Fin n) (Fin n) R) :=
    Semigroup.mem_center_iff.2 fun g => (hEc g).symm
  rw [Matrix.center_eq_scalar_image] at hmem
  obtain ⟨c, hcmem, rfl⟩ := hmem
  have hcc : c * c = c := hinj _ _ (by rw [map_mul]; exact hE.eq)
  have hccen : ∀ x : R, c * x = x * c := fun x => (Semigroup.mem_center_iff.1 hcmem x).symm
  rcases h c hcc hccen with h0 | h1
  · exact Or.inl (by rw [h0, map_zero])
  · exact Or.inr (by rw [h1, map_one])

/-- **Morita invariance** (`MP_1`).  DART-unrecorded (`METAPROP_000001` has no record for
`PROP_000038`).

Free from `MP_2_P_38` and `MP_8_P_38` through the generic `MP_1_of_MP_2_and_MP_8` bridge
(`DartLean/Slop/Matrix/Morita.lean`).  Both halves are really the single classical fact that Morita
equivalent rings have isomorphic centres. -/
@[dart_metaproperty]
theorem MP_1_P_38 : MP_1 P_38 := MP_1_of_MP_2_and_MP_8 MP_2_P_38 MP_8_P_38

/-! ### Polynomial and power series rings (`MP_12`/`MP_14`) — **both true**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000038`).

Same engine as `P_37` (`DartLean/Slop/Polynomial/PolynomialPowerSeriesIdempotent.lean`), plus the observation
that `constantCoeff` carries a *central* element of `R[X]`/`R⟦X⟧` to a central element of `R`
(test against the constants `C r`). -/

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000038`). -/
@[dart_metaproperty]
theorem MP_12_P_38 : MP_12 P_38 := by
  dsimp [MP_12, P_38]
  intro R _ h f hf hc
  refine polynomial_eq_zero_or_one_of_isIdempotentElem hf
    (h _ (hf.map (Polynomial.constantCoeff (R := R))) fun r => ?_)
  have := congrArg (fun p : Polynomial R => p.coeff 0) (hc (Polynomial.C r))
  simpa [Polynomial.mul_coeff_zero] using this

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000038`). -/
@[dart_metaproperty]
theorem MP_14_P_38 : MP_14 P_38 := by
  dsimp [MP_14, P_38]
  intro R _ h f hf hc
  refine powerSeries_eq_zero_or_one_of_isIdempotentElem hf
    (h _ (hf.map (PowerSeries.constantCoeff (R := R))) fun r => ?_)
  have := congrArg (fun p : PowerSeries R => PowerSeries.constantCoeff p) (hc (PowerSeries.C r))
  simpa using this

end DartLean
