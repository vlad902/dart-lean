module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.PowerSeries.PowerSeriesJacobson
public import DartLean.Slop.NCAdicCompletion.Engines

@[expose] public section

universe u

namespace DartLean

/-!
DART records a single positive metaproperty for `PROP_000096` ("quasi-duo", every maximal left
ideal is two-sided): `METAPROP_000004` (passes to quotient rings).

Same reduction as `P_84`: identify `I.ringCon.Quotient` with `R ⧸ I.asIdeal` via
`TwoSidedIdeal.ringConQuotientRingEquiv`. For a maximal ideal `J : Ideal (R ⧸ I.asIdeal)`, its
pullback `J.comap π` along the surjective quotient map `π` is again maximal
(`Ideal.comap_isMaximal_of_surjective`), hence two-sided by hypothesis on `R`; push the
absorption condition back forward using surjectivity of `π` (every element of `J` and of
`R ⧸ I.asIdeal` lifts along `π`).
-/

@[dart_metaproperty]
theorem MP_4_P_96 : MP_4 P_96 := by
  dsimp [MP_4]
  intro R _ I hI h
  apply P_96.well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
  dsimp [P_96] at h ⊢
  intro J hJ x hx r
  set π := Ideal.Quotient.mk I.asIdeal with hπ
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hJ' : (J.comap π).IsMaximal := Ideal.comap_isMaximal_of_surjective (f := π) hsurj
  obtain ⟨x', hx', hx'eq⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp
    (by rwa [Ideal.map_comap_of_surjective π hsurj] : x ∈ Ideal.map π (J.comap π))
  obtain ⟨r', hr'eq⟩ := hsurj r
  have := h (J.comap π) hJ' x' hx' r'
  rw [← hx'eq, ← hr'eq, ← map_mul, ← Ideal.map_comap_of_surjective π hsurj J]
  exact (Ideal.mem_map_iff_of_surjective π hsurj).mpr ⟨x' * r', this, rfl⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000096`).

Degenerate: *every* commutative ring is quasi-duo (indeed duo), and the center of any ring is
commutative, so the hypothesis on `R` is never used. -/
theorem P_96_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_96.left R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro I _ x hx r
    exact I.mul_mem_right r hx

@[dart_metaproperty]
theorem MP_10_P_96 : MP_10 P_96 :=
  MP_10_of_forall_isMulCommutative P_96 P_96_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000096`).

Degenerate, exactly as `MP_10_P_96` above: every commutative ring is quasi-duo, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_96 : MP_9 P_96 :=
  MP_9_of_forall_isMulCommutative P_96 P_96_of_isMulCommutative

/-! ### Corners (`MP_7`, `MP_8`) -/

/-- **Every corner of a left quasi-duo ring is left quasi-duo** — DART-unrecorded
(`METAPROP_000007` and `METAPROP_000008` both have no record for `PROP_000096`).  **No fullness is used**, so this is the stronger `MP_7`.

Classical: R. Y. C. Yu, *On quasi-duo rings*, Glasgow Math. J. **37** (1995) 21–31; A. Dugas &
T. Y. Lam, *Quasi-duo rings and stable range descent*, J. Pure Appl. Algebra **195** (2005)
243–259, §2 (quasi-duo-ness descends to corner rings).  Note quasi-duo is emphatically **not**
Morita invariant — `Mₙ(k)` for `n ≥ 2` has maximal left ideals that are not two-sided — so the
matrix leg `MP_2` is false and only the corner leg survives; same true-corner/false-matrix split
as `P_7`, `P_92`, `P_98`, `P_104`, `P_105`.

The proof is 20 lines and uses only `Corner.toIdeal` (`DartLean/Slop/Matrix/Corner.lean`), the left ideal
`R·M + R·(1-e)` of `R` attached to a left ideal `M` of `eRe`:

* `M` maximal ⟹ `R·M + R·(1-e) ≠ ⊤`, since `1` in it would put `proj 1 = e = 1` inside `M`;
* extend it to a maximal left ideal `m` of `R`, which is two-sided by hypothesis;
* `m ∩ eRe` is then a *proper* left ideal of `eRe` (properness because `1 - e ∈ m` already, so
  `e ∈ m` would give `1 ∈ m`) containing `M`, hence **equal** to `M` by maximality;
* and `m ∩ eRe` visibly absorbs right multiplication by `eRe`, because `m` does by `R`.

The degenerate case `e = 0` is harmless: the zero ring has no maximal left ideals at all. -/
@[dart_metaproperty]
theorem MP_7_P_96 : MP_7 P_96 := by
  dsimp [MP_7, P_96, RingProperty.left]
  intro R _ e he h M hM x hx r
  -- the companion left ideal `R·M + R·(1-e)` of `R`
  set I : Ideal R := Corner.toIdeal he M with hI
  have hIne : I ≠ ⊤ := by
    intro hc
    refine hM.ne_top (eq_top_iff.2 fun q _ => ?_)
    have h1 : (1 : R) ∈ I := hc ▸ Submodule.mem_top
    have := Corner.proj_mem_of_mem_toIdeal he M h1 1
    rw [one_mul] at this
    have hone : Corner.proj he (1 : R) = 1 :=
      Subtype.ext (by change e * 1 * e = e; simpa using he.eq)
    rw [hone] at this
    simpa using M.mul_mem_left q this
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hIne
  -- `m` is two-sided by hypothesis
  have hm2 : ∀ y ∈ m, ∀ t : R, y * t ∈ m := h m hm
  -- `m ∩ eRe` is a proper left ideal of `eRe` containing `M`, hence equal to `M`
  have hMle : M ≤ Corner.cornerIdeal he m := fun q hq =>
    hIm (Corner.val_mem_toIdeal he M hq)
  have hne : Corner.cornerIdeal he m ≠ ⊤ := by
    intro hc
    refine hm.ne_top (eq_top_iff.2 fun y _ => ?_)
    have hemem : e ∈ m := by
      have h1' : (1 : he.Corner) ∈ Corner.cornerIdeal he m := hc ▸ Submodule.mem_top
      exact (Corner.mem_cornerIdeal he).1 h1'
    have h1 : (1 : R) ∈ m := by
      have := m.add_mem hemem (hIm (Corner.one_sub_mem_toIdeal he M))
      simpa using this
    simpa using m.mul_mem_left y h1
  have hMeq : M = Corner.cornerIdeal he m := hM.eq_of_le hne hMle
  -- conclude
  rw [hMeq] at hx ⊢
  exact hm2 x.val hx r.val

/-- **The full-idempotent corner**, a free specialization of `MP_7_P_96`. -/
@[dart_metaproperty]
theorem MP_8_P_96 : MP_8 P_96 := MP_8_of_MP_7 MP_7_P_96

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property holds for every commutative
ring (P_96_of_isMulCommutative), this closes both DART-unrecorded pairs at once. -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000096`).  Degenerate, exactly as `MP_9_P_96`/`MP_10_P_96`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_96 : MP_11 P_96 :=
  MP_11_of_forall_isMulCommutative P_96 P_96_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000096`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_96 : MP_15 P_96 :=
  MP_15_of_forall_isMulCommutative P_96 P_96_of_isMulCommutative

/-! ### Products (`MP_5`, `MP_6`) -/

/-- **Quasi-duo has an elementwise `∀∃` characterization**:

`R` is left quasi-duo `↔ ∀ u r : R, ∃ s t : R, s * u + t * (1 - u * r) = 1`,

i.e. `R u + R (1 - u r) = R` for all `u, r`.

*Why*: the right-hand side says no proper left ideal can contain both `u` and `1 - u * r`.

`←` Let `M` be a maximal left ideal, `x ∈ M`, `r ∈ R`, and suppose `x * r ∉ M`.  Maximality gives
`m + a * x * r = 1` for some `m ∈ M`, `a ∈ R`; put `u := a * x ∈ M`.  Then `1 - u * r = m ∈ M`, so
the criterion writes `1` as a left combination of two elements of `M` — contradiction.

`→` Conversely, if `R u + R (1 - u r) ≠ R` for some `u, r`, extend that proper left ideal to a
maximal left ideal `M` (Krull).  Then `u ∈ M`, so `u * r ∈ M` by quasi-duoness, and also
`1 - u * r ∈ M`, forcing `1 ∈ M`.

The point is that the witnesses `s, t` depend only on the *pair* `(u, r)` — no ideal of `R`
appears — which is exactly what a product over an arbitrary index type can handle. -/
theorem P_96_iff (R : Type u) [Ring R] :
    P_96.left R ↔ ∀ u r : R, ∃ s t : R, s * u + t * (1 - u * r) = 1 := by
  constructor
  · intro h u r
    by_contra hcon
    set J : Ideal R := Ideal.span {u} ⊔ Ideal.span {1 - u * r} with hJdef
    have hJ : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ J := htop ▸ Submodule.mem_top
      rw [hJdef, Submodule.mem_sup] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hb
      refine hcon ⟨s, t, ?_⟩
      rw [← hs, ← ht] at hab
      simpa [smul_eq_mul] using hab
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
    have hu : u ∈ M := hJM (Submodule.mem_sup_left (Ideal.subset_span rfl))
    have hv : 1 - u * r ∈ M := hJM (Submodule.mem_sup_right (Ideal.subset_span rfl))
    have hone : (1 : R) ∈ M := by simpa using M.add_mem hv (h M hM u hu r)
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr hone)
  · intro h I hI x hx r
    by_contra hxr
    have htop : I ⊔ Ideal.span {x * r} = ⊤ := by
      by_contra hne
      exact hxr (hI.eq_of_le hne le_sup_left ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
    have h1 : (1 : R) ∈ I ⊔ Ideal.span {x * r} := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨s, t, hst⟩ := h (c * x) r
    have hu : c * x ∈ I := I.mul_mem_left c hx
    have hb' : b = c * x * r := by rw [← hc, smul_eq_mul, mul_assoc]
    have hv : 1 - c * x * r ∈ I := by
      have h1a : (1 : R) - c * x * r = a := by rw [← hab, hb']; simp
      rw [h1a]; exact ha
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr
      (hst ▸ I.add_mem (I.mul_mem_left s hu) (I.mul_mem_left t hv)))

/-- **Arbitrary products.**  DART-unrecorded (`METAPROP_000006` has no record for `PROP_000096`).

Maximal left ideals of an infinite product are *not* coordinatewise (they sit over ultrafilters on
the index set), so the ideal-lattice route is hopeless here.  `P_96_iff` bypasses it entirely:
left quasi-duo is the pairwise condition `∀ u r, ∃ s t, s * u + t * (1 - u * r) = 1`, whose
witnesses are chosen one coordinate at a time and reassembled — exactly the `MP_6_P_94`
(Ore-set) / `MP_6_P_84` (duo) pattern.  Only `Classical.choice` is used, never finiteness. -/
@[dart_metaproperty]
theorem MP_6_P_96 : MP_6.{u} P_96 := by
  dsimp [MP_6, RingProperty.left]
  intro ι _ R _ h
  refine (P_96_iff _).mpr fun u r => ?_
  choose s t hst using fun i => (P_96_iff (R i)).mp (h i) (u i) (r i)
  exact ⟨s, t, funext fun i => hst i⟩

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000096`) —
immediate from the stronger `MP_6_P_96`. -/
@[dart_metaproperty]
theorem MP_5_P_96 : MP_5.{u} P_96 := MP_5_of_MP_6 MP_6_P_96

/-! ### Power series rings (`MP_14`) — **TRUE** -/

open PowerSeries in
/-- **The image of a left ideal under a surjective ring hom is a left ideal.**  Stated by hand
(rather than via `Ideal.map`, whose `span` wrapper would then have to be unwound) because the
`MP_14` proof below needs the *literal* image. -/
def imageIdeal {R S : Type u} [Ring R] [Ring S] (π : R →+* S) (hπ : Function.Surjective π)
    (M : Ideal R) : Ideal S where
  carrier := π '' M
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, M.add_mem ha hb, by simp⟩
  zero_mem' := ⟨0, M.zero_mem, by simp⟩
  smul_mem' := by
    rintro s _ ⟨a, ha, rfl⟩
    obtain ⟨r, rfl⟩ := hπ s
    exact ⟨r * a, M.mul_mem_left r ha, by simp⟩

theorem mem_imageIdeal_iff {R S : Type u} [Ring R] [Ring S] {π : R →+* S}
    {hπ : Function.Surjective π} {M : Ideal R} {s : S} :
    s ∈ imageIdeal π hπ M ↔ ∃ a ∈ M, π a = s := Iff.rfl

/-- **The image of a maximal left ideal containing `ker π` is maximal.**  The usual
correspondence, proved directly for the literal image (`Ideal.map_isMaximal_of_surjective` in
Mathlib is stated for `Ideal.map`, and only over commutative rings). -/
theorem imageIdeal_isMaximal {R S : Type u} [Ring R] [Ring S] {π : R →+* S}
    (hπ : Function.Surjective π) {M : Ideal R} (hker : RingHom.ker π ≤ M) (hM : M.IsMaximal) :
    (imageIdeal π hπ M).IsMaximal := by
  constructor
  constructor
  · -- `imageIdeal π hπ M ≠ ⊤`
    intro htop
    have h1 : (1 : S) ∈ imageIdeal π hπ M := htop ▸ Submodule.mem_top
    obtain ⟨a, haM, ha⟩ := h1
    have : (1 : R) - a ∈ RingHom.ker π := by
      simp [RingHom.mem_ker, ha]
    have h2 : (1 : R) ∈ M := by
      have := M.add_mem (hker this) haM
      simpa using this
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h2 isUnit_one)
  · -- maximality
    intro K hK
    -- pull `K` back
    set K' : Ideal R := K.comap π with hK'
    have hMK' : M < K' := by
      refine lt_of_le_of_ne (fun a ha => ?_) ?_
      · exact hK.le ⟨a, ha, rfl⟩
      · rintro rfl
        obtain ⟨s, hsK, hsM⟩ := IsConcreteLE.exists_of_lt hK
        obtain ⟨u, rfl⟩ := hπ s
        exact hsM ⟨u, hsK, rfl⟩
    have : K' = ⊤ := hM.out.2 _ hMK'
    have h1 : (1 : R) ∈ K' := this ▸ Submodule.mem_top
    have : (1 : S) ∈ K := by simpa [hK', Ideal.mem_comap] using h1
    exact Ideal.eq_top_of_isUnit_mem K this isUnit_one

open PowerSeries in
/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000096`).  `MP_14 P_96` is **true**: `R⟦X⟧` is left quasi-duo whenever `R` is.

*Mechanism.*  By `mem_jacobson_powerSeries_iff` (`DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`)
`J(R⟦X⟧) = constantCoeff⁻¹(J(R))`, so in particular `ker (constantCoeff) ⊆ J(R⟦X⟧)`, and every
maximal left ideal `M` of `R⟦X⟧` contains `J(R⟦X⟧)` and hence `ker (constantCoeff)`.  So `M` is
the full preimage of its own image `N = constantCoeff '' M`, which is a maximal left ideal of `R`
by the surjective correspondence.  Two-sidedness of `N` (the hypothesis on `R`) then transports
straight back up: `constantCoeff (f * g) = constantCoeff f * constantCoeff g ∈ N`, so `f * g ∈ M`.

Note this is the exact *opposite* behaviour to `MP_12` (false, derived by the closure): `J(R[X])` is nil, so a
maximal left ideal of `R[X]` need not come from `R` at all, and the quaternion witness kills it
(`ℍ[X]·(X - i)` is maximal but not two-sided).
Every maximal left ideal of `R⟦X⟧` contains `X`, which is the whole difference. -/
@[dart_metaproperty]
theorem MP_14_P_96 : MP_14.{u} P_96 := by
  dsimp [MP_14, P_96, RingProperty.left]
  intro R _ h M hM f hf g
  have := hM
  let π : R⟦X⟧ →+* R := (constantCoeff : R⟦X⟧ →+* R)
  have hsurj : Function.Surjective π := fun r => ⟨C r, by simp [π]⟩
  have hker : RingHom.ker π ≤ M := by
    intro u hu
    have hu0 : (constantCoeff u : R) = 0 := hu
    have : u ∈ Ring.jacobson R⟦X⟧ := by
      rw [mem_jacobson_powerSeries_iff, hu0]
      exact Submodule.zero_mem _
    exact Ring.jacobson_le_of_isMaximal (m := M) this
  have hNmax : (imageIdeal π hsurj M).IsMaximal := imageIdeal_isMaximal hsurj hker hM
  have hmem : π (f * g) ∈ imageIdeal π hsurj M := by
    rw [map_mul]
    exact h _ hNmax (π f) ⟨f, hf, rfl⟩ (π g)
  obtain ⟨a, haM, ha⟩ := hmem
  have hd : f * g - a ∈ RingHom.ker π := by
    simp [RingHom.mem_ker, ha]
  have := M.add_mem (hker hd) haM
  simpa using this

/-! ### `I`-adic completions (`MP_13`) — **TRUE** -/

/-- **`I`-adic completions.**  DART-unrecorded (`METAPROP_000013` has no record for
`PROP_000096`).  Via the elementwise criterion `P_96_iff`: given `u r : R̂`, the quotient
`R ⧸ I` is quasi-duo (`MP_4_P_96`), so `s' π(u) + t' (1 - π(u) π(r)) = 1` there; lifting `s', t'`
to `s, t`, the element `w = s u + t (1 - u r)` maps to `1` under `π : R̂ ↠ R ⧸ I`, hence is a unit
(`NCAdicCompletion.isUnit_of_isUnit_evalOneRingHom`: `ker π ≤ J(R̂)`), and `w⁻¹ s, w⁻¹ t` are the
required witnesses in `R̂`. -/
@[dart_metaproperty]
theorem MP_13_P_96 : MP_13.{u} P_96 := by
  intro R _ I _ hI hR
  have hQ : P_96.left (R ⧸ I) := NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_96 I hI hR
  refine (P_96_iff _).mpr fun u r ↦ ?_
  obtain ⟨s', t', h⟩ := (P_96_iff (R ⧸ I)).mp hQ (NCAdicCompletion.evalOneRingHom I u)
    (NCAdicCompletion.evalOneRingHom I r)
  obtain ⟨s, rfl⟩ := NCAdicCompletion.evalOneRingHom_surjective I s'
  obtain ⟨t, rfl⟩ := NCAdicCompletion.evalOneRingHom_surjective I t'
  have hw : IsUnit (s * u + t * (1 - u * r)) :=
    NCAdicCompletion.isUnit_of_isUnit_evalOneRingHom I (by
      simp only [map_add, map_mul, map_sub, map_one, h, isUnit_one])
  refine ⟨↑hw.unit⁻¹ * s, ↑hw.unit⁻¹ * t, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact hw.val_inv_mul

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_96` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). This is the
left-handed form of Lam–Dugas, *Quasi-duo rings and stable range descent*, J. Pure Appl. Algebra
195 (2005), Theorem 3.2(6): `R` is left quasi-duo iff `Rx + R(xy - 1) = R` for all `x, y`. -/
@[dart_metaproperty]
theorem MP_16_P_96 : MP_16 P_96 := by
  refine ⟨{.all (.all (.ex (.ex (.eqs {X 2 * X 0 + X 3 * (X 0 * X 1 - 1) - 1}))))},
    fun {R} _ _ ↦ ?_⟩
  have key : P_96.left R ↔ ∀ x y : R, ∃ a b, a * x + b * (x * y - 1) = 1 := by
    change (∀ I : Ideal R, I.IsMaximal → ∀ x ∈ I, ∀ r : R, x * r ∈ I) ↔ _
    refine ⟨fun h x y ↦ ?_, fun h I hI x hx r ↦ ?_⟩
    · by_contra hne
      push Not at hne
      have hJ : Ideal.span {x} ⊔ Ideal.span {x * y - 1} ≠ ⊤ := by
        intro htop
        obtain ⟨p, hp, q, hq, hpq⟩ :=
          Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span {x} ⊔ _)
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hp
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hq
        exact hne a b hpq
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hJ
      have hxM : x ∈ M := hJM (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
      have h1 : x * y - 1 ∈ M := hJM (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      refine hM.ne_top ((Ideal.eq_top_iff_one M).mpr ?_)
      simpa using M.sub_mem (h M hM x hxM y) h1
    · by_contra hxr
      have hlt : I < I ⊔ Ideal.span {x * r} := lt_of_le_of_ne le_sup_left fun heq ↦
        hxr (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have htop := hI.out.2 _ hlt
      obtain ⟨m, hm, z, hz, hmz⟩ :=
        Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ I ⊔ Ideal.span {x * r})
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨a, b, hab⟩ := h (c * x) r
      have h1 : c * x ∈ I := I.mul_mem_left c hx
      have h2 : c * x * r - 1 ∈ I := by
        have : c * x * r - 1 = -m := by rw [← hmz]; noncomm_ring
        rw [this]
        exact I.neg_mem hm
      exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr
        (hab ▸ I.add_mem (I.mul_mem_left a h1) (I.mul_mem_left b h2)))
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
