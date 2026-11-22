module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.RingProperties.P_53.Def
public import DartLean.Slop.Regular.WeaklyCleanMatrix
public import DartLean.Slop.Regular.WeaklyCleanCorner
public import DartLean.Slop.PowerSeries.PowerSeriesRegular


@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_53` (weakly clean)

DART records `MP_1` (Morita), `MP_2` (matrix rings — Šter's Proposition 3.3(i), the
Peirce-decomposition converse of `MP_7_P_53`, proved in `DartLean/Slop/Regular/WeaklyCleanMatrix.lean`;
`MP_1` is then free from it via `DartLean.Morita`'s `MP_1_of_MP_2_and_MP_8` bridge),
`MP_5`/`MP_6` (finite/arbitrary products, the former
via the generic `MP_5_of_MP_6` bridge), `MP_7`/`MP_8` (corner rings `eRe`, the full-idempotent case
via the generic `MP_8_of_MP_7` bridge).

* `MP_6_P_53` is a direct elementwise argument: apply weak-cleanness of each factor and assemble
  the idempotent/unit/remainder witnesses componentwise (mirroring `isClean_pi` in
  `DartLean/Slop/Regular/StableRange.lean`).
* `MP_7_P_53` holds for an **arbitrary** idempotent (no fullness needed) and is J. Šter, *Corner
  rings of a clean ring need not be clean*, Comm. Algebra 40 (2012), 1595–1604, Proposition
  3.3(ii), transcribed. Unlike `P_13`/`P_27` (both closed by the elementary "extend by `1 - e`,
  project back down" argument), weakly clean's defining equation mixes an idempotent *and* a unit
  *and* an arbitrary remainder coefficient non-linearly (`a - e - u = (1 - e) * r * a`), so that
  projection trick does not go through; Šter instead conjugates the global witnesses into the
  corner: `ε = e u e u⁻¹ g` is the new idempotent and `e v e` the new unit, where
  `v = (1 - (1 - g)(1 - e) u⁻¹ g) u`. -/

/-- **Matrix rings `M_n(R)`, `n > 0`, over a weakly clean ring.** The "in particular" clause of
J. Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra 40 (2012), Proposition
3.3(i): the *converse* of the corner result `MP_7_P_53`, i.e. `eRe` and `(1-e)R(1-e)` weakly clean
⟹ `R` weakly clean, applied inductively to `e = E₁₁` in `Mₙ(R)`. Both halves live in
`DartLean/Slop/Regular/WeaklyCleanMatrix.lean`: `P53.weaklyClean_of_corner` transcribes Šter's explicit
Peirce-block computation (flatly — a block matrix `[[α,β],[γ,δ]]` *is* the ring element
`α + β + γ + δ`, so no block-matrix ring isomorphism is needed), and `P53.weaklyClean_matrix`
runs the induction on the block-diagonal idempotent `diag(1,0)` using the corner equivalences of
`DartLean/Slop/Regular/CleanMatrix.lean`. -/
@[dart_metaproperty]
theorem MP_2_P_53 : MP_2 P_53 := by
  dsimp [MP_2, RingProperty.left]
  intro R _ n hn hR
  exact P53.weaklyClean_matrix hR n hn

/-- **Arbitrary products of weakly clean rings are weakly clean.** Apply weak-cleanness of each
factor and assemble the idempotent/unit/remainder witnesses componentwise. -/
@[dart_metaproperty]
theorem MP_6_P_53 : MP_6 P_53 := by
  dsimp [MP_6, RingProperty.left]
  intro ι _ R _ hR a
  choose e u r he hu ha using fun i => hR i (a i)
  have hidem : IsIdempotentElem e := by funext i; exact (he i).eq
  have hex : ∀ i, ∃ v : R i, u i * v = 1 ∧ v * u i = 1 := by
    intro i
    obtain ⟨U, hU⟩ := hu i
    exact ⟨((U⁻¹ : (R i)ˣ) : R i), by rw [← hU]; exact U.mul_inv, by rw [← hU]; exact U.inv_mul⟩
  choose v hv1 hv2 using hex
  have hunit : IsUnit u := ⟨⟨u, v, by funext i; exact hv1 i, by funext i; exact hv2 i⟩, rfl⟩
  exact ⟨e, u, r, hidem, hunit, by funext i; exact ha i⟩

@[dart_metaproperty]
theorem MP_5_P_53 : MP_5 P_53 := MP_5_of_MP_6 MP_6_P_53

/-- **The corner `eRe` for an arbitrary idempotent `e`** (no fullness needed): a corner of a
weakly clean ring is weakly clean.

This is J. Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra 40 (2012),
1595–1604, Proposition 3.3(ii) (restated as Proposition 2.5 of *Weakly clean rings*, J. Algebra
401 (2014), 1–12), transcribed verbatim.

Given `a ∈ eRe`, weak cleanness of `a` in `R` supplies `g ∈ Id(R)`, `u ∈ U(R)` and `r` with
`a - g - u = (1 - g) r a`. Write `f = 1 - e`, `k = 1 - g`, `w = u⁻¹`. Since `a f = 0` one gets
`g f + u f = 0`, hence `e w g f = 0`, i.e. `e w g ∈ eRe`; the conjugate-flavoured element
`ε = e u e w g` is then idempotent, the one nontrivial identity being
`(e w g)(e u e) = e w g u`.

Separately `n = k f w g` squares to `0` (because `g k = 0`), so `v = (1 - n) u` is a unit of `R`,
and the computation `v f = -f` (hence also `v⁻¹ f = -f`) is exactly what makes `e v e` a unit of
`eRe`, with inverse `e v⁻¹ e`.

Finally `ε (a - ε - e v e) = 0`, so `a - ε - e v e = (e - ε)(a - ε - e v e)`, and
`ε + e v e = (e u e w + e u f w k)(g + u) ∈ Ra`; hence `a - ε - e v e = (e - ε)(e s e) a` for the
explicit `s = 1 - (e u e w + e u f w k)(1 - k r)`. The computation is
`P53.exists_corner_of_weaklyClean`. -/
@[dart_metaproperty]
theorem MP_7_P_53 : MP_7 P_53 := by
  dsimp [MP_7, RingProperty.left]
  intro R _ e he hR a
  have heA : e * a.val = a.val := Corner.mul_val he a
  obtain ⟨g, v, vi, s, hgg, heg, hge, hev, hve, hevi, hvie, hvvi, hviv, hfin⟩ :=
    P53.exists_corner_of_weaklyClean he heA (Corner.val_mul he a) (hR a.val)
  refine ⟨Corner.proj he g, Corner.proj he v, Corner.proj he s, ?_, ?_, ?_⟩
  · refine Subtype.ext ?_
    change e * g * e * (e * g * e) = e * g * e
    simp only [heg, hge, hgg]
  · refine ⟨⟨Corner.proj he v, Corner.proj he vi, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change e * v * e * (e * vi * e) = e
      simp only [hev, hve, hevi, hvie, hvvi]
    · change e * vi * e * (e * v * e) = e
      simp only [hev, hve, hevi, hvie, hviv]
  · refine Subtype.ext ?_
    change a.val - e * g * e - e * v * e = (e - e * g * e) * (e * s * e) * a.val
    simp only [heg, hge, hev, hve]
    rw [hfin]
    calc (e - g) * s * a.val = (e * e - g * e) * s * (e * a.val) := by rw [he.eq, hge, heA]
      _ = (e - g) * (e * s * e) * a.val := by noncomm_ring

/-- **The full-idempotent corner.** Free specialization of `MP_7_P_53` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_53 : MP_8 P_53 := MP_8_of_MP_7 MP_7_P_53

/-- **Morita invariance.** Derived from `MP_2_P_53`/`MP_8_P_53` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`) — matching Šter's own remark that Proposition
2.5/3.3 "in particular implies that the weakly clean property is Morita invariant". -/
@[dart_metaproperty]
theorem MP_1_P_53 : MP_1 P_53 := MP_1_of_MP_2_and_MP_8 MP_2_P_53 MP_8_P_53

/-! ## Quotients (`MP_4`) -/

/-- **Quotients of a weakly clean ring are weakly clean.**  DART-unrecorded (`METAPROP_000004`
has no record for `PROP_000053`).

Šter's defining condition is **purely positive and equational**: for each `a` there exist `e, u,
r` with `e` idempotent, `u` a unit, and `a - e - u = (1 - e) * r * a`.  Every ingredient is
preserved by an arbitrary ring hom — `IsIdempotentElem.map`, `IsUnit.map`, and the ring
operations — so it suffices to lift `a` along the surjection and push the whole witness triple
forward.  (Contrast `not_MP_9_P_53` (`P_53/MetaRefutations.lean`): localization is *not* a
surjection onto `T = R[1/x]`… it is, but there `R = k⟦x,y⟧` is weakly clean and `T` is not *because it is a
domain*, so no lift exists in the first place — `MP_9`'s structure map `R → T` is **not**
surjective, which is exactly why `MP_4` and `MP_9` split here.)

Neither `I ≠ ⊤` nor `Nontrivial` is used: the argument is valid for every surjective ring hom,
the zero ring included. -/
@[dart_metaproperty]
theorem MP_4_P_53 : MP_4 P_53 := by
  dsimp [MP_4, P_53, RingProperty.left]
  intro R _ I _ hR a
  obtain ⟨x, rfl⟩ := I.ringCon.mk'_surjective a
  obtain ⟨e, u, r, he, hu, hx⟩ := hR x
  refine ⟨I.ringCon.mk' e, I.ringCon.mk' u, I.ringCon.mk' r, he.map _, hu.map _, ?_⟩
  have := congrArg I.ringCon.mk' hx
  simpa only [map_sub, map_mul, map_one] using this

/-! ### Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000053`).

Same mechanism as `MP_14_P_52` (clean): `constantCoeff : R⟦X⟧ ↠ R` has the ring-hom section `C`,
its kernel `(X)` lies in `J(R⟦X⟧)` (`DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`), and units of
`R⟦X⟧` are exactly the series with unit constant coefficient.  Here the witness is even more
direct than in the clean case: transplant `e` and `r` along `C` and *define* the unit to be
whatever the weak-cleanness equation forces, `u := a - C e - (1 - C e) * C r * a`; its constant
coefficient is the unit `u₀` supplied by `R`, so it is a unit of `R⟦X⟧`, and the required
identity holds by construction.

Contrast `MP_12 P_53`, DART-recorded **false**.  Nicholson–Zhou, *Clean general rings*, J. Algebra
**291** (2005) 297–311, and Ahn–Anderson, *Weakly clean rings and almost clean rings*, Rocky
Mountain J. Math. **36** (2006) 783–798, record the same power-series-vs-polynomial split for the
clean family. -/

open PowerSeries in
/-- **Power series rings over a weakly clean ring are weakly clean.** -/
@[dart_metaproperty]
theorem MP_14_P_53 : MP_14 P_53 := by
  dsimp [MP_14, P_53, RingProperty.left]
  intro R _ hR a
  obtain ⟨e, u, r, he, hu, heq⟩ := hR (constantCoeff a)
  refine ⟨C e, a - C e - (1 - C e) * C r * a, C r, IsIdempotentElem.powerSeries_C he, ?_, by abel⟩
  refine isUnit_powerSeries_of_constantCoeff ?_
  have hcc : constantCoeff (a - C e - (1 - C e) * C r * a) = u := by
    simp only [map_sub, map_mul, map_one, constantCoeff_C]
    rw [← heq]
    abel
  rw [hcc]
  exact hu

open AdicCompletion in
/-- **`MP_13` (adic completion) holds for `P_53`** (Šter's weakly clean), DART-unrecorded.  As for `MP_13_P_52`: lift `e'` to an idempotent of `R̂`, lift `r'` by
`NCAdicCompletion.ofRingHom`, and the remaining term `a - e - (1 - e) r a` maps to the unit `u'`,
hence is a unit. -/
@[dart_metaproperty]
theorem MP_13_P_53.{u} : MP_13.{u} P_53 := by
  intro R _ I _ _ hR a
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (NCAdicCompletion.evalOneRingHom I a)
  obtain ⟨e', u', r', he', hu', hsum⟩ := hR a'
  obtain ⟨e, he, hee⟩ :=
    NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq I (he'.map (Ideal.Quotient.mk I))
  set r := NCAdicCompletion.ofRingHom I r'
  have hr : NCAdicCompletion.evalOneRingHom I r = Ideal.Quotient.mk I r' := rfl
  refine ⟨e, a - e - (1 - e) * r * a, r, he,
    NCAdicCompletion.isUnit_of_isUnit_evalOneRingHom I ?_, by noncomm_ring⟩
  have : Ideal.Quotient.mk I u' = Ideal.Quotient.mk I (a' - e' - (1 - e') * r' * a') := by
    congr 1; rw [← hsum]; noncomm_ring
  rw [map_sub, map_sub, map_mul, map_mul, map_sub, map_one, hee, hr, ← ha']
  have hu := hu'.map (Ideal.Quotient.mk I)
  rw [this] at hu
  simpa using hu

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_53` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_53 : MP_16 P_53 := by
  refine ⟨{.all (.ex (.ex (.ex (.ex (.eqs {X 1 * X 1 - X 1, X 2 * X 3 - 1, X 3 * X 2 - 1,
    X 0 - X 1 - X 2 - (1 - X 1) * X 4 * X 0})))))}, fun {R} _ _ ↦ ?_⟩
  have key : P_53.left R ↔
      ∀ a : R, ∃ e, e * e = e ∧
      ∃ u w, u * w = 1 ∧ w * u = 1 ∧ ∃ r, a - e - u = (1 - e) * r * a := by
    change (∀ a : R, ∃ e u r : R, IsIdempotentElem e ∧ IsUnit u ∧ a - e - u = (1 - e) * r * a) ↔ _
    refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
    · obtain ⟨e, u, r, he, hu, h3⟩ := h a
      obtain ⟨w, h1, h2⟩ := isUnit_iff_exists.mp hu
      exact ⟨e, he, u, w, h1, h2, r, h3⟩
    · obtain ⟨e, he, u, w, h1, h2, r, h3⟩ := h a
      exact ⟨e, u, r, he, isUnit_iff_exists.mpr ⟨w, h1, h2⟩, h3⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
