module

public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_70.Def
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

universe u

namespace DartLean

namespace T_100045Aux

variable {R : Type u} [Ring R]

/-! ## The `P_72` bridge

`p_72_left_iff_isLeftRickartRing` translates `P_72.left` into Mathlib-style left Rickart rings;
`T_100004` and `P_72/MetaRefutations.lean` use it from here. -/

/-- A left ideal is `R e` for an idempotent `e` exactly when it is the set of elements fixed by
right multiplication by `e`. -/
theorem eq_span_singleton_iff {e : R} (he : IsIdempotentElem e) (L : Ideal R) :
    L = Ideal.span {e} ↔ ∀ x : R, x ∈ L ↔ x * e = x := by
  constructor
  · rintro rfl x
    exact ⟨fun hx => (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx,
      fun hx => Submodule.mem_span_singleton.mpr ⟨x, by rw [smul_eq_mul, hx]⟩⟩
  · intro h
    ext x
    rw [h x]
    exact ⟨fun hx => Submodule.mem_span_singleton.mpr ⟨x, by rw [smul_eq_mul, hx]⟩,
      fun hx => (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx⟩

/-- DART's `P_72.left` (the left annihilator of every element is a direct summand of `R`) is the
elementwise `IsLeftRickartRing` of `DartLean/Slop/Annihilators/Rickart.lean`. -/
theorem p_72_left_iff_isLeftRickartRing : P_72.left R ↔ IsLeftRickartRing R := by
  rw [P_72_left_iff_exists_isIdempotentElem]
  constructor
  · intro h a
    obtain ⟨e, he, hL⟩ := h a
    exact ⟨e, he, fun x => by simpa using (eq_span_singleton_iff he _).mp hL x⟩
  · intro h x
    obtain ⟨e, he, hx⟩ := h x
    exact ⟨e, he, (eq_span_singleton_iff he _).mpr fun y => by simpa using hx y⟩

end T_100045Aux

variable {R : Type u} [Ring R]

/-- *"ring is Noetherian on the right AND ring is Rickart on the right `===>` ring is Ore ring on
the right."*

**Source.** L. W. Small, *Hereditary rings*, Proc. Nat. Acad. Sci. U.S.A. **55** (1966) 25–27,
**Theorem 2, p. 26**: *if `R` is a Noetherian hereditary ring then `Q(R)` exists and is an
Artinian hereditary ring.* The existence half is DaRT's `PROP_000094` (Ore ring); the "and is
Artinian hereditary" half is a statement about a different ring and has no DaRT-expressible
column, so it is not part of the rule (see **E8**). Small's note gives no proof; the proof
formalized here is McConnell–Robson, *Noncommutative Noetherian Rings*, **§5.4.2, p. 160**, on
top of their **§4.1** (the reduced rank and Small's criterion).

**T_100045 proposed the hereditary row; this strengthens it to the Rickart row.** Small himself
remarks at the end of §2 (p. 27) that *"all the theorems in this section remain true on replacing
'hereditary' by 'principal right ideals are projective'"* — and "principal right ideals are
projective" is exactly DaRT's `PROP_000072` (Rickart / p.p.). The proof genuinely never uses more
than that: it needs the annihilator of a single element to be a summand, nothing about arbitrary
ideals. Since DaRT already derives Rickart from hereditary on the same side (`LOG_000058`
hereditary ⟹ semihereditary, `LOG_000059` semihereditary ⟹ Rickart), the Rickart row *implies*
T_100045's original hereditary row inside DaRT's own closure, so the Rickart row is what `LOG.yaml`
records. `T_100045_hereditary` below is the hereditary corollary, i.e. Small's Theorem 2 exactly
as stated in the PNAS note.

**Handedness.** All three atoms of the row — `has(3,64)`, `has(3,72)`, `has(3,94)` — carry the
*same* side code `3` ("on the right"), so the left-handed reading below (`.left` throughout, per
this repo's convention) is the honest mirror image of the rule, exactly as for
`LOG_000392`/`T_392`. Concretely: `P_64.left R` is `IsNoetherianRing R` (left Noetherian),
`P_72.left R` is "the *left* annihilator of every element is a summand of `R`" (left Rickart) and
`P_94.left R` is `Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`, Mathlib's *left* Ore
condition on the (two-sided) regular elements.

**Proof chain.** Three files, all new:

* `DartLean/Slop/ChainConditions/ReducedRank.lean` (stage 1) — the reduced rank `ρ₀` over a semiprime left Goldie
  ring (MR 4.1.1), and `IsLeftOreRing`.
* `DartLean/Slop/Localization/SmallCriterion.lean` (stage 2) — the reduced rank relative to a nilpotent ideal
  (MR 4.1.2–4.1.4) and **Small's criterion** `Small.isLeftOreRing_of_regMod_nilRad_le`: a left
  Noetherian ring in which every element regular modulo the prime radical is regular is left Ore.
  MR's own route to Theorem 2 runs through exactly this criterion, so stages 1–2 are not
  avoidable detours.
* `DartLean/Slop/Localization/HereditaryOre.lean` (stage 3) —
  `isLeftOreRing_of_isLeftRickartRing_of_isNoetherianRing`, which feeds the criterion: left
  Rickart makes `l(c) = R e`, and `c` regular mod the prime radical pushes `e` into that nil
  ideal, so `e = 0` and `l(c) = 0`; `Rickart.lean`'s `isRightBaerRing_of_isLeftRickartRing`
  (Small's *other* theorem, Lam (7.55)) makes `R` right Rickart too, and the mirrored argument
  kills `r(c)`. -/
@[dart_ring_theorem]
theorem T_100045 : P_64.left R ∧ P_72.left R → P_94.left R := by
  rintro ⟨hnoeth, hrick⟩
  have hnoeth' : IsNoetherianRing R := hnoeth
  have hore : IsLeftOreRing R :=
    isLeftOreRing_of_isLeftRickartRing_of_isNoetherianRing hnoeth'
      (T_100045Aux.p_72_left_iff_isLeftRickartRing.mp hrick)
  exact ⟨T_254Aux.oreSetOfExists fun r s => by
    obtain ⟨u, v, hu, huv⟩ := hore r (s : R) s.property
    exact ⟨⟨u, hu⟩, v, huv⟩⟩

/-- **Small's Theorem 2 as the PNAS note states it**, and as **T_100045** originally proposed the row:
*"ring is Noetherian on the right AND ring is hereditary on the right `===>` ring is Ore ring on
the right."*

This is the corollary of `T_100045` obtained from `isLeftRickartRing_of_isLeftHereditaryRing`
(a projective principal left ideal `R c` splits the surjection `R ↠ R c`, so `l(c)` is a summand).
DaRT already derives `has(3,72)` from `has(3,70)` on the same side via `LOG_000058` + `LOG_000059`,
so this row is subsumed by `T_100045`'s and is *not* recorded in `LOG.yaml`. -/
theorem T_100045_hereditary : P_64.left R ∧ P_70.left R → P_94.left R := by
  rintro ⟨hnoeth, hher⟩
  exact T_100045 ⟨hnoeth,
    T_100045Aux.p_72_left_iff_isLeftRickartRing.mpr
      (isLeftRickartRing_of_isLeftHereditaryRing hher)⟩

end DartLean
