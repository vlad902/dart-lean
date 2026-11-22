module

public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Localization.GordonOreHelpers
public import DartLean.Slop.RingTheorems.T_254

@[expose] public section

universe u

namespace DartLean

/-! # `T_100756` — left semihereditary ∧ finite left uniform dimension ⟹ left Ore

**Source.**  Chatters–Hajarnavis, *Rings with Chain Conditions* (Pitman RNM 44, 1980),
Theorem 8.13 (Gordon), read in the mirror: a left 2-hereditary ring with enough idempotents and
the left essentiality condition (`ℓ(c) = 0 ⟹ R c` essential) has a semiprimary classical left
quotient ring; in particular its regular elements form a left Ore set.  The hypotheses:

* left semihereditary ⟹ left 2-hereditary (trivially);
* finite left uniform dimension ⟹ no infinite set of orthogonal idempotents (the `R eᵢ` would be
  independent) ⟹ enough idempotents (C–H p. 112);
* left semihereditary ⟹ left p.p. ⟹ left nonsingular (C–H Lemma 8.3), and a left nonsingular
  ring of finite left uniform dimension has the left essentiality condition (C–H p. 117;
  `Goldie.isEssential_range_mulRight` here).

**Proof formalized here** (`DartLean/Slop/Localization/GordonOreHelpers.lean`).  It does not follow C–H's
route through the prime radical (their Lemma 8.12 and Theorem 8.10).  It inducts over corner rings
on a bound for orthogonal families of idempotents, which finite left uniform dimension supplies:

* both corners `eRe` of a left semihereditary ring of finite left uniform dimension are again left
  semihereditary (`MP_7_P_71`) and of finite left uniform dimension
  (`GordonOre.hasFiniteUniformDimension_corner`): if `eRe α₀, eRe α₁, …` were independent in
  `eRe`, for finite `T ∌ i` the kernel of `R αᵢ ⊕ Σ_{j ∈ T} R αⱼ ↠ R αᵢ + Σ_{j ∈ T} R αⱼ` is a
  summand killed by `e`, hence zero, so the `R αᵢ` would be independent in `R`;
* if `e R (1 - e) = 0` with `e ≠ 0, 1`, left Ore passes from `eRe` and `(1-e)R(1-e)` to `R`
  (`GordonOre.Tri.isLeftOreRing`).  The key step is `M γ = M` for `M = (1-e)Re` and `γ` regular in
  `eRe`, proved by induction on idempotents below `1 - e`;
* if there is no such `e`, then `R` is semiprime (Small's lemma `isRightBaerRing_of_isLeftRickartRing`
  makes `l(RaR) = R g` a two-sided ideal), and Goldie's theorem applies.
-/

variable {R : Type u} [Ring R]

/-- **T_100756** (matching `T_100756/LOG.yaml`, side codes `2:71 ∧ 2:85 ⟹ 2:94`): *a left
semihereditary ring of finite left uniform dimension is left Ore.*  Chatters–Hajarnavis Thm 8.13
(Gordon), mirrored. -/
@[dart_ring_theorem]
theorem T_100756 : P_71.left R ∧ P_85.left R → P_94.left R := by
  rintro ⟨hsh, hdim⟩
  have hore : IsLeftOreRing R := GordonOre.isLeftOreRing_of_semihereditary hsh hdim
  exact ⟨T_254Aux.oreSetOfExists fun r s => by
    obtain ⟨u, v, hu, huv⟩ := hore r (s : R) s.property
    exact ⟨⟨u, hu⟩, v, huv⟩⟩

/-- **T_100756, mirror** (side codes `3:71 ∧ 3:85 ⟹ 3:94`): `T_100756` at `Rᵐᵒᵖ`. -/
theorem T_100756_right : P_71.right R ∧ P_85.right R → P_94.right R :=
  T_100756 (R := Rᵐᵒᵖ)

end DartLean
