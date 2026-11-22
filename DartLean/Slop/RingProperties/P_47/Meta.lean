module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.RingProperties.P_47.MatrixExchange
public import DartLean.Slop.PowerSeries.PowerSeriesRegular
public import DartLean.Slop.NCAdicCompletion.Engines


@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_47` (exchange rings)

DART records `MP_4` (quotient rings), `MP_5`/`MP_6` (finite/arbitrary products, the former via the
generic `MP_5_of_MP_6` bridge), `MP_7`/`MP_8` (corner rings `eRe`, the full-idempotent case via the
generic `MP_8_of_MP_7` bridge from the stronger unconditional `MP_7`).

* `MP_4_P_47` is a one-liner from `IsExchange.surjective` (`DartLean/Slop/Regular/StableRange.lean`),
  already proved there for arbitrary surjective ring homs — no fullness/properness of the ideal is
  ever used, matching what `MP_4`'s own hypothesis (`I ≠ ⊤`) allows.
* `MP_6_P_47` is a direct elementwise argument: apply the exchange condition of each factor and
  assemble the witnesses componentwise.
* `MP_7_P_47` is Nicholson's Proposition 1.10 (*Lifting idempotents and exchange rings*, Trans.
  Amer. Math. Soc. **229** (1977), 269–278, p. 272): *if `R` is suitable then `eRe` is suitable,
  for any idempotent `e`* — no fullness of `e` needed. The proof follows Nicholson exactly: for
  `x ∈ eRe`, apply criterion-1 suitability of `x` in `R` (obtained from the exchange condition via
  the `P47`/`ExchangeElem` machinery already in this repo) to get an idempotent `f` with
  `f - x = y*(x - x*x)`; then `f*e = f` (since `x*e = x`), so `g := e*f` is idempotent and lies in
  `eRe`, and `g - x = (e*y*e)*(x - x*x)` witnesses suitability of `x` *in* `eRe`.

`MP_1_P_47`/`MP_2_P_47` (Morita invariance, matrix rings) are **DART-unrecorded bonus facts**:
DART's `metaproperties.yaml` has no entry at all for `PROP_000047` under `METAPROP_000001` or
`METAPROP_000002` (neither `true` nor `false`), so they match no `has_metaproperty: true` record
and should not be counted against DART's denominator. Both are true
(Nicholson, op. cit., Corollary 2.6, via Warfield's Theorem 2 and Crawley–Jónsson); unlike the
semipotent case in `DartLean/Slop/RingProperties/P_48/Meta.lean` they are *not* free from the
infrastructure this repo already had, and `DartLean/Slop/RingProperties/P_47/MatrixExchange.lean`
develops the missing half (Crawley–Jónsson and Warfield's converse, elementwise) to close them. -/

/-- **Quotients of exchange rings are exchange.** A one-liner from `IsExchange.surjective`, which
was already proved for an arbitrary surjective ring hom (not just quotients by proper ideals) —
`MP_4`'s hypothesis `I ≠ ⊤` is simply never used. -/
@[dart_metaproperty]
theorem MP_4_P_47 : MP_4 P_47 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I _ hR
  have hex : IsExchange R := hR
  exact IsExchange.surjective hex I.ringCon.mk' I.ringCon.mk'_surjective

/-- **Arbitrary products of exchange rings are exchange.** Apply the exchange condition
componentwise (using choice to pick witnesses for every factor at once) and assemble the results;
`IsIdempotentElem`/sum equalities on a Pi ring are pointwise definitionally, so `funext` reduces
each conjunct to the per-factor witness directly. -/
@[dart_metaproperty]
theorem MP_6_P_47 : MP_6 P_47 := by
  dsimp [MP_6, RingProperty.left]
  intro ι _ R _ hR α β hαβ
  have hR' : ∀ i, IsExchange (R i) := fun i => hR i
  have hαβ' : ∀ i, α i + β i = 1 := fun i => congrFun hαβ i
  choose r s hr hs hrs using fun i => hR' i (α i) (β i) (hαβ' i)
  refine ⟨r, s, ?_, ?_, ?_⟩
  · funext i; exact hr i
  · funext i; exact hs i
  · funext i; exact hrs i

@[dart_metaproperty]
theorem MP_5_P_47 : MP_5 P_47 := MP_5_of_MP_6 MP_6_P_47

/-- **The corner `eRe` for an arbitrary idempotent** (Nicholson, Prop. 1.10, p. 272: "If `R` is
suitable the ring `eRe` is suitable"). No fullness hypothesis on `e` is needed.

For `x ∈ eRe` (so `e*x = x = x*e`), criterion-1 suitability of `x` in `R`
(`isSuitableElem_of_isExchange`) gives an idempotent `f` with `f - x = y*(x - x*x)`; since `f*e = f`
(the defect equation combined with `x*e=x`) the element `g := e*f` is idempotent, lies in `eRe`, and
`g - x = (e*y*e)*(x - x*x)`, witnessing suitability of `x` *in the ring `eRe`* — whence
`IsExchange eRe` by `isExchange_of_forall_isSuitableElem`.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000047`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_47 : MP_7 P_47 := by
  dsimp [MP_7, RingProperty.left]
  intro R _ e he hR
  have hex : IsExchange R := hR
  change IsExchange he.Corner
  apply ExchangeElem.isExchange_of_forall_isSuitableElem
  rintro ⟨x, hxmem⟩
  have hxe : x * e = x := Corner.val_mul he ⟨x, hxmem⟩
  have hex' : e * x = x := Corner.mul_val he ⟨x, hxmem⟩
  obtain ⟨f, hf, y, hy⟩ := ExchangeElem.isSuitableElem_of_isExchange hex x
  have hxxe : x * x * e = x * x := by rw [mul_assoc, hxe]
  have hfval : f = x + y * (x - x * x) := by
    have := hy; linear_combination (norm := noncomm_ring) this
  have hfe : f * e = f := by
    have h1 : (x - x * x) * e = x - x * x := by rw [sub_mul, hxe, hxxe]
    calc f * e = (x + y * (x - x * x)) * e := by rw [hfval]
      _ = x * e + y * ((x - x * x) * e) := by noncomm_ring
      _ = x + y * (x - x * x) := by rw [hxe, h1]
      _ = f := hfval.symm
  set g := e * f with hgdef
  have hgg : g * g = g := by
    have hcomp : e * f * (e * f) = e * (f * e) * f := by noncomm_ring
    rw [hgdef, hcomp, hfe, mul_assoc, hf.eq]
  have hemem : e * g = g := by rw [hgdef, ← mul_assoc, he.eq]
  have hmeme : g * e = g := by rw [hgdef, mul_assoc, hfe]
  refine ⟨⟨g, (Subsemigroup.mem_corner_iff he).mpr ⟨hemem, hmeme⟩⟩, Subtype.ext hgg,
    Corner.proj he y, ?_⟩
  refine Subtype.ext ?_
  change g - x = e * y * e * (x - x * x)
  have hex2 : e * (x * x) = x * x := by rw [← mul_assoc, hex']
  have hexx : e * (x - x * x) = x - x * x := by rw [mul_sub, hex', hex2]
  have hstep0 : e * (f - x) = e * f - x := by rw [mul_sub, hex']
  have hkey : e * y * e * (x - x * x) = e * (y * (x - x * x)) := by
    rw [mul_assoc (e * y) e (x - x * x), hexx, mul_assoc]
  calc g - x = e * f - x := by rw [hgdef]
    _ = e * (f - x) := hstep0.symm
    _ = e * (y * (x - x * x)) := by rw [hy]
    _ = e * y * e * (x - x * x) := hkey.symm

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_47` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_47 : MP_8 P_47 := MP_8_of_MP_7 MP_7_P_47

/-- **Matrix rings** (`MP_2`), *not recorded by DART*.

`Mₙ(R)` is an exchange ring whenever `R` is (Nicholson, op. cit., Corollary 2.6, which he states
for corners: *`R` is suitable iff `eRe` and `(1-e)R(1-e)` are*). Nicholson deduces it from two
**module**-theoretic inputs — Warfield's theorem (`end M` is an exchange ring iff `M` has the
finite exchange property, = Nicholson's Theorem 2.1) and the Crawley–Jónsson closure of that
property under finite direct sums — and writes, right after Corollary 2.6, that "it would be of
interest to see a direct ring-theoretic proof of this".

`DartLean/Slop/RingProperties/P_47/MatrixExchange.lean` gives that direct proof: every module
occurring in Warfield's two directions and in Crawley–Jónsson is a principal left ideal `S ∙ e` of
the single ring `S = M_{(Fin n ⊕ Fin 1)²}(R)`, so the whole argument runs on idempotents and left
ideals, on top of `AraExchange.exchange₂_ofCorner` (Warfield's forward direction, already
available). See `IsExchange.matrix` there. -/
@[dart_metaproperty]
theorem MP_2_P_47 : MP_2 P_47 := by
  dsimp [MP_2, RingProperty.left]
  intro R _ n hn hR
  exact IsExchange.matrix (R := R) hR n hn

/-- **Morita invariance** (`MP_1`), *not recorded by DART*: the generic `MP_1_of_MP_2_and_MP_8`
bridge (`DartLean/Slop/Matrix/Morita.lean`) turns matrix-stability plus full-corner-stability into Morita
invariance, and both inputs are proved above. -/
@[dart_metaproperty]
theorem MP_1_P_47 : MP_1 P_47 := MP_1_of_MP_2_and_MP_8 MP_2_P_47 MP_8_P_47

/-! ### Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000047`).

Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229** (1977)
269–278, **Prop. 1.5**, p. 270:
`R` is suitable (= exchange) iff `R/J(R)` is suitable and idempotents lift modulo `J(R)` — together
with the remark immediately after it (p. 271) that the statement stays true with `J(R)` replaced
by **any ideal `A ⊆ J(R)`**.  For `S = R⟦X⟧` and `I = (X) = ker (constantCoeff)` both hypotheses
are free: `(X) ⊆ J(R⟦X⟧)` (`X_mem_jacobson_powerSeries`), and idempotents lift along the ring-hom
section `C : R →+* R⟦X⟧` of `constantCoeff`.

The proof below is Nicholson's lifting argument specialized and made explicit, so that no general
theory is needed.  Given `a + b = 1` in `R⟦X⟧`, apply exchange in `R` to the constant coefficients
to get `e = a₀r₀` and `f = b₀s₀` idempotent with `e + f = 1` (hence `ef = fe = 0`), and set

  `t := a * C (r₀ * e) + b * C (s₀ * f)`.

Then `constantCoeff t = e·e + f·f = 1`, so `t` is a **unit** of `R⟦X⟧`, and the orthogonality
`fe = ef = 0` collapses the cross terms to `t * C e = a * C (r₀ * e)` and
`t * C f = b * C (s₀ * f)`.  Conjugating by `t` therefore produces the required decomposition:
`a * (C (r₀e) * t⁻¹) = t (C e) t⁻¹` and `b * (C (s₀f) * t⁻¹) = t (C f) t⁻¹` are orthogonal
idempotents summing to `t (C 1) t⁻¹ = 1`.

Contrast `MP_12 P_47`, DART-recorded **false**: for polynomials `X ∉ J(R[X])`, so `t` need not be
a unit and the conjugation step has nothing to conjugate by. -/

open PowerSeries in
/-- **Power series rings over an exchange ring are exchange rings.**  Nicholson, Trans. Amer.
Math. Soc. **229** (1977), Prop. 1.5 + the following remark (idempotent lifting modulo an ideal
inside the radical), specialized to `(X) ⊆ J(R⟦X⟧)`.  The conjugating unit `t` below is exactly
Nicholson's `u = 1 - f + a`, transported through the section `C`. -/
@[dart_metaproperty]
theorem MP_14_P_47 : MP_14 P_47 := by
  dsimp [MP_14, P_47, RingProperty.left]
  intro R _ hR a b hab
  have hab0 : constantCoeff a + constantCoeff b = 1 := by rw [← map_add, hab, map_one]
  obtain ⟨r₀, s₀, hr, hs, hrs⟩ := hR (constantCoeff a) (constantCoeff b) hab0
  obtain ⟨e, he_def⟩ : ∃ e : R, e = constantCoeff a * r₀ := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : R, f = constantCoeff b * s₀ := ⟨_, rfl⟩
  rw [← he_def] at hr hrs
  rw [← hf_def] at hs hrs
  have hf_eq : f = 1 - e := by rw [← hrs]; abel
  have hef : e * f = 0 := by rw [hf_eq, mul_sub, mul_one, hr]; abel
  have hfe : f * e = 0 := by rw [hf_eq, sub_mul, one_mul, hr]; abel
  obtain ⟨t, ht_def⟩ : ∃ t : R⟦X⟧, t = a * C (r₀ * e) + b * C (s₀ * f) := ⟨_, rfl⟩
  have htc : constantCoeff t = 1 := by
    rw [ht_def]
    simp only [map_add, map_mul, constantCoeff_C]
    rw [← mul_assoc, ← mul_assoc, ← he_def, ← hf_def, hr, hs]
    exact hrs
  have hte : t * C e = a * C (r₀ * e) := by
    rw [ht_def, add_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_assoc r₀,
      mul_assoc s₀, hr, hfe, mul_zero, map_zero, mul_zero, add_zero]
  have htf : t * C f = b * C (s₀ * f) := by
    rw [ht_def, add_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_assoc r₀,
      mul_assoc s₀, hs, hef, mul_zero, map_zero, mul_zero, zero_add]
  obtain ⟨w, hw⟩ := isUnit_powerSeries_of_constantCoeff (f := t) (by rw [htc]; exact isUnit_one)
  have hinv : (↑w⁻¹ : R⟦X⟧) * t = 1 := by rw [← hw]; exact w.inv_mul
  have hinv' : t * (↑w⁻¹ : R⟦X⟧) = 1 := by rw [← hw]; exact w.mul_inv
  have hA : a * (C (r₀ * e) * (↑w⁻¹ : R⟦X⟧)) = t * C e * (↑w⁻¹ : R⟦X⟧) := by
    rw [hte, mul_assoc]
  have hB : b * (C (s₀ * f) * (↑w⁻¹ : R⟦X⟧)) = t * C f * (↑w⁻¹ : R⟦X⟧) := by
    rw [htf, mul_assoc]
  have hconj : ∀ g : R, g * g = g →
      IsIdempotentElem (t * C g * (↑w⁻¹ : R⟦X⟧)) := by
    intro g hg
    unfold IsIdempotentElem
    calc t * C g * (↑w⁻¹ : R⟦X⟧) * (t * C g * (↑w⁻¹ : R⟦X⟧))
        = t * C g * ((↑w⁻¹ : R⟦X⟧) * t) * C g * (↑w⁻¹ : R⟦X⟧) := by simp only [mul_assoc]
      _ = t * C g * (↑w⁻¹ : R⟦X⟧) := by
          rw [hinv, mul_one, mul_assoc t, ← map_mul, hg]
  refine ⟨C (r₀ * e) * (↑w⁻¹ : R⟦X⟧), C (s₀ * f) * (↑w⁻¹ : R⟦X⟧), ?_, ?_, ?_⟩
  · rw [hA]; exact hconj e hr
  · rw [hB]; exact hconj f hs
  · rw [hA, hB, ← add_mul, ← mul_add, ← map_add, hrs, map_one, mul_one, hinv']

/-- **Nicholson's lifting criterion, along a surjection** (W. K. Nicholson, *Lifting idempotents
and exchange rings*, Trans. Amer. Math. Soc. **229** (1977), 269–278, Prop. 1.5 / Cor. 2.4 shape):
if `f : A ↠ B` has `ker f ≤ J(A)`, idempotents lift along `f`, and `B` is an exchange ring, then
`A` is an exchange ring.

Step 1 (idempotents lift *strongly* modulo `K = ker f`): if `z - z² ∈ K`, lift `f z` to an
idempotent `x`; then `u = x z + (1 - x)(1 - z) ≡ 1 (mod K)` is a unit, `x u = x z` and
`(1 - x) u = (1 - x)(1 - z)`, so `e = u⁻¹ x u` is an idempotent with `e ∈ A z` and
`1 - e ∈ A (1 - z)`, i.e. `z` is suitable.  Step 2: `ExchangeElem.isSuitableElem_of_quotient`
transports suitability from `A ⧸ K ≅ B` back to `A`. -/
theorem isExchange_of_surjective_of_ker_le_jacobson.{v} {A B : Type v} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson A)
    (hlift : ∀ e : B, IsIdempotentElem e → ∃ x : A, IsIdempotentElem x ∧ f x = e)
    (hB : IsExchange B) : IsExchange A := by
  have strong : ∀ z : A, z - z * z ∈ RingHom.ker f → ExchangeElem.IsSuitableElem z := by
    intro z hz
    have hfz : IsIdempotentElem (f z) := by
      have := RingHom.mem_ker.mp hz
      rw [map_sub, map_mul, sub_eq_zero] at this
      exact this.symm
    obtain ⟨x, hx, hxz⟩ := hlift (f z) hfz
    set u := x * z + (1 - x) * (1 - z) with hu_def
    have hfu : f u = 1 := by
      rw [hu_def, map_add, map_mul, map_mul, map_sub, map_sub, map_one, hxz, hfz.eq,
        hfz.one_sub.eq]
      abel
    obtain ⟨w, hw⟩ := NCAdicCompletion.isUnit_of_isUnit_map f hf hker (u := u)
      (by rw [hfu]; exact isUnit_one)
    have hxu : x * u = x * z := by
      rw [hu_def, mul_add, ← mul_assoc, ← mul_assoc, hx.eq, mul_sub x 1 x, mul_one, hx.eq,
        sub_self, zero_mul, add_zero]
    have hxu' : (1 - x) * u = (1 - x) * (1 - z) := by
      rw [hu_def, mul_add, ← mul_assoc, ← mul_assoc, hx.one_sub.eq, sub_mul 1 x x, one_mul,
        hx.eq, sub_self, zero_mul, zero_add]
    have hwu : (↑w⁻¹ : A) * u = 1 := by rw [← hw, Units.inv_mul]
    have he : IsIdempotentElem ((↑w⁻¹ : A) * x * u) := by
      unfold IsIdempotentElem
      calc (↑w⁻¹ : A) * x * u * ((↑w⁻¹ : A) * x * u)
          = (↑w⁻¹ : A) * x * (u * (↑w⁻¹ : A)) * x * u := by simp only [mul_assoc]
        _ = (↑w⁻¹ : A) * x * u := by
          rw [← hw, Units.mul_inv, mul_one, mul_assoc (↑w⁻¹ : A) x x, hx.eq]
    refine ExchangeElem.isSuitableElem_of_left_witnesses he (r := (↑w⁻¹ : A) * x)
      (s := (↑w⁻¹ : A) * (1 - x)) (by rw [mul_assoc, hxu, mul_assoc]) ?_
    calc 1 - (↑w⁻¹ : A) * x * u = (↑w⁻¹ : A) * ((1 - x) * u) := by
          rw [sub_mul, one_mul, mul_sub, hwu, ← mul_assoc]
      _ = (↑w⁻¹ : A) * (1 - x) * (1 - z) := by rw [hxu', mul_assoc]
  have hQ : IsExchange (A ⧸ RingHom.ker f) :=
    hB.surjective (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom
      (RingHom.quotientKerEquivOfSurjective hf).symm.surjective
  exact ExchangeElem.isExchange_of_forall_isSuitableElem fun a ↦
    ExchangeElem.isSuitableElem_of_quotient strong
      (ExchangeElem.isSuitableElem_of_isExchange hQ _)

/-- **`MP_13` (`I`-adic completion) holds for `P_47`** (exchange), over noncommutative rings;
DART-unrecorded.  `π : R̂ ↠ R ⧸ I` has kernel in `J(R̂)` (`ker_evalOneRingHom_le_jacobson`),
idempotents lift along it (`exists_isIdempotentElem_evalOneRingHom_eq`), and `R ⧸ I` is exchange
(`MP_4_P_47`); conclude by `isExchange_of_surjective_of_ker_le_jacobson`. -/
@[dart_metaproperty]
theorem MP_13_P_47.{u} : MP_13.{u} P_47 := by
  intro R _ I _ hI hR
  exact isExchange_of_surjective_of_ker_le_jacobson (NCAdicCompletion.evalOneRingHom I)
    (NCAdicCompletion.evalOneRingHom_surjective I)
    (NCAdicCompletion.ker_evalOneRingHom_le_jacobson I)
    (fun e he ↦ NCAdicCompletion.exists_isIdempotentElem_evalOneRingHom_eq I he)
    (NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_47 I hI hR)

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_47` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_47 : MP_16 P_47 := by
  refine ⟨{.all (.ex (.ex (.eqs {X 0 * X 1 * (X 0 * X 1) - X 0 * X 1,
    (1 - X 0) * X 2 * ((1 - X 0) * X 2) - (1 - X 0) * X 2, X 0 * X 1 + (1 - X 0) * X 2 - 1})))},
    fun {R} _ _ ↦ ?_⟩
  have key : P_47.left R ↔
      ∀ a : R, ∃ r, a * r * (a * r) = a * r ∧
      ∃ s, (1 - a) * s * ((1 - a) * s) = (1 - a) * s ∧ a * r + (1 - a) * s = 1 := by
    change (∀ a b : R, a + b = 1 → ∃ r s : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * s) ∧
      a * r + b * s = 1) ↔ _
    refine ⟨fun h a ↦ ?_, fun h a b hab ↦ ?_⟩
    · obtain ⟨r, s, h1, h2, h3⟩ := h a (1 - a) (by abel)
      exact ⟨r, h1, s, h2, h3⟩
    · obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
      obtain ⟨r, h1, s, h2, h3⟩ := h a
      exact ⟨r, s, h1, h2, h3⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
