module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_13.Def
public import DartLean.Slop.Regular.MatrixUnitRegular
public import DartLean.Slop.RingProperties.P_14.Meta


@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_13` (unit regular)

DART records `MP_1` (Morita — now free from `MP_2` + `MP_8` via `DartLean.Morita`'s
`MP_1_of_MP_2_and_MP_8`), `MP_2` (matrix rings, Goodearl 4.7 — see below), `MP_4` (quotient rings), `MP_5`/`MP_6`
(finite/arbitrary products, the former via the generic `MP_5_of_MP_6` bridge), `MP_7`/`MP_8`
(corner rings `eRe`, the full-idempotent case via the generic `MP_8_of_MP_7` bridge from the
stronger unconditional `MP_7`).

* `MP_4_P_13` is a one-liner from the new `IsUnitRegular.surjective`
  (`DartLean/Slop/Regular/StableRange.lean`), proved for an arbitrary surjective ring hom — `MP_4`'s
  hypothesis `I ≠ ⊤` is never used.
* `MP_6_P_13` reuses the already-proved `isUnitRegular_pi` (`DartLean/Slop/Regular/StableRange.lean`)
  directly.
* `MP_7_P_13` (**any** idempotent `e`, no fullness needed) is T. Y. Lam and W. Murray, *Unit
  regular elements in corner rings*, Bull. Hong Kong Math. Soc. 1 (1997), 61–65, Corollary (of
  their Theorem, via the equivalence `(1) ⟺ (2)` there): given `a ∈ eRe`, extend to
  `A := a + f ∈ R` (`f := 1 - e`) — this is unit regular in `R` since *all* of `R` is — and unwind
  a witness unit `U` of `R` (with `A = A U A`) into a unit of `eRe`. Lam–Murray's proof is already
  an elementary "corner projection" argument avoiding any Morita/endomorphism-ring machinery (their
  whole point, since the *only* previously known proof went through the Ehrlich–Handelman
  characterization of unit-regular endomorphism rings); this file reproduces it with `A := a + f`
  specialized to their case `b = f` (the identity of `fRf`), which trivializes their "`b` is not a
  zero-divisor of `fRf`" hypothesis. -/

/-- **Matrix rings `Mₙ(R)` over a unit-regular ring are unit regular.**

This is Goodearl, *Von Neumann Regular Rings*, 2nd ed. (Krieger, 1991), **Corollary 4.7**
(the matrix case), whose only known proof runs through cancellation of finitely generated
projective modules. `DartLean/Slop/Regular/IdempotentCancellation.lean` and
`DartLean/Slop/Regular/MatrixUnitRegular.lean` carry out exactly that argument, but rewritten
**entirely inside the ring** via the dictionary "f.g. projective ↔ idempotent, isomorphism ↔
Murray–von Neumann equivalence `DartLean.IsoIdemElem e f := ∃ x y, x * y = e ∧ y * x = f`":

* Goodearl **4.1 `(d) ⟹ (a)`** becomes `isUnitRegular_of_idemEquiv_compl`: a von Neumann regular
  ring in which equivalent idempotents have equivalent complements is unit regular (given a
  reflexive inverse `b` of `a`, an equivalence `1 - ab ≅ 1 - ba` supplies `c`, `d` with `b + c` a
  unit inverse to `a + d` and `a(b+c)a = a`).
* Goodearl **4.13** (a module whose endomorphism ring has stable range one cancels) becomes
  `DartLean.IsoIdemElem.cancel_of_cornerSR1`, a pure Peirce computation with the idempotents
  `κ = g₁ + h₁ t y` and `ρ = κ w s`, finished by `DartLean.IsoIdemElem.compl_of_same` (complements of the
  *same* summand are isomorphic — not a cancellation statement).
* Goodearl **4.5** (`R` cancels from f.g. projectives) becomes `hasCancel1_of_cornerSR1` plus
  `HasCancel1.add`; the free block `1 ∈ Mₙ(R)` is the sum of the `n` rank-one matrix units, whose
  corners are copies of `R`, and `R` has stable range one because it is unit regular
  (`isStableRange1'_of_isUnitRegular`, the mirror of `isStableRange1_of_isUnitRegular`).

Assembling these inside `M₃(Mₙ(R))` gives internal cancellation for `Mₙ(R)`
(`idemEquiv_one_sub_matrix`), and `MP_2_P_14` supplies the von Neumann regularity that
`isUnitRegular_matrix` still needs. -/
@[dart_metaproperty]
theorem MP_2_P_13 : MP_2 P_13 := by
  dsimp [MP_2, RingProperty.left]
  intro R _ n hn hR
  have hur : IsUnitRegular R := hR
  exact isUnitRegular_matrix hur
    (MP_2_P_14 n hn (isVonNeumannRegular_of_isUnitRegular hur))

/-- **Quotients of unit-regular rings are unit regular.** A one-liner from
`IsUnitRegular.surjective`, which holds for an arbitrary surjective ring hom — `MP_4`'s hypothesis
`I ≠ ⊤` is never used. -/
@[dart_metaproperty]
theorem MP_4_P_13 : MP_4 P_13 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I _ hR
  have hur : IsUnitRegular R := hR
  exact hur.surjective I.ringCon.mk' I.ringCon.mk'_surjective

/-- **Arbitrary products of unit-regular rings are unit regular.** `isUnitRegular_pi`, proved
componentwise. -/
@[dart_metaproperty]
theorem MP_6_P_13 : MP_6 P_13 := by
  dsimp [MP_6, RingProperty.left]
  intro ι _ R _ hR
  exact isUnitRegular_pi hR

@[dart_metaproperty]
theorem MP_5_P_13 : MP_5 P_13 := MP_5_of_MP_6 MP_6_P_13

/-- **The corner `eRe` for an arbitrary idempotent `e`** (no fullness needed): a corner of a
unit-regular ring is unit regular (Lam–Murray, 1997).

Given `a ∈ eRe`, extend to `A := a.1 + f ∈ R` (`f := 1 - e`), unit regular in `R` since all of `R`
is: `A = A * U * A` for some unit `U`. Projecting `U` and `V := U⁻¹` onto the corner
(`e * (U - U*f*U) * e` and `e * V * e`) produces mutually inverse elements of `eRe`, using only
four Peirce-block identities (`e*A=a.1`, `A*e=a.1`, `f*A=f`, `A*f=f`, hence `a.1*U*a.1=a.1`,
`a.1*U*f=0`, `f*U*f=f`) that follow from `A = AUA` and `a.1 ∈ eRe` alone. -/
@[dart_metaproperty]
theorem MP_7_P_13 : MP_7 P_13 := by
  dsimp [MP_7, RingProperty.left]
  intro R _ e he hR
  have hur : IsUnitRegular R := hR
  change IsUnitRegular he.Corner
  intro a
  have hee : e * e = e := he.eq
  set f : R := 1 - e with hf_def
  have hef : e * f = 0 := by rw [hf_def, mul_sub, mul_one, hee, sub_self]
  have hfe : f * e = 0 := by rw [hf_def, sub_mul, one_mul, hee, sub_self]
  have hff : f * f = f := he.one_sub.eq
  have hea : e * a.val = a.val := Corner.mul_val he a
  have hae : a.val * e = a.val := Corner.val_mul he a
  have haf : a.val * f = 0 := by rw [hf_def, mul_sub, mul_one, hae, sub_self]
  have hfa : f * a.val = 0 := by rw [hf_def, sub_mul, one_mul, hea, sub_self]
  set A : R := a.val + f with hA_def
  have heA : e * A = a.val := by rw [hA_def, mul_add, hea, hef, add_zero]
  have hAe : A * e = a.val := by rw [hA_def, add_mul, hae, hfe, add_zero]
  have hfA : f * A = f := by rw [hA_def, mul_add, hfa, hff, zero_add]
  have hAf : A * f = f := by rw [hA_def, add_mul, haf, hff, zero_add]
  obtain ⟨U, hU⟩ := hur A
  set V : R := ((U⁻¹ : Rˣ) : R) with hV_def
  have hUV : (U : R) * V = 1 := U.mul_inv
  have hVU : V * (U : R) = 1 := U.inv_mul
  -- The three Peirce-block facts about `U` derived from `A = A * U * A`.
  have F2 : a.val * (U : R) * a.val = a.val := by
    have step : e * (A * (U : R) * A) * e = a.val * (U : R) * a.val := by
      calc e * (A * (U : R) * A) * e = (e * A) * (U : R) * (A * e) := by noncomm_ring
        _ = a.val * (U : R) * a.val := by rw [heA, hAe]
    rw [← hU, heA, hae] at step
    exact step.symm
  have F3 : a.val * (U : R) * f = 0 := by
    have step : e * (A * (U : R) * A) * f = a.val * (U : R) * f := by
      calc e * (A * (U : R) * A) * f = (e * A) * (U : R) * (A * f) := by noncomm_ring
        _ = a.val * (U : R) * f := by rw [heA, hAf]
    rw [← hU, heA, haf] at step
    exact step.symm
  have F5 : f * (U : R) * f = f := by
    have step : f * (A * (U : R) * A) * f = f * (U : R) * f := by
      calc f * (A * (U : R) * A) * f = (f * A) * (U : R) * (A * f) := by noncomm_ring
        _ = f * (U : R) * f := by rw [hfA, hAf]
    rw [← hU, hfA, hff] at step
    exact step.symm
  -- The candidate unit of `eRe` and its inverse.
  set u' : R := e * ((U : R) - (U : R) * f * (U : R)) * e with hu'_def
  set v' : R := e * V * e with hv'_def
  have hau'a : a.val * u' * a.val = a.val := by
    have step : a.val * u' * a.val = a.val * ((U : R) - (U : R) * f * (U : R)) * a.val := by
      calc a.val * u' * a.val = (a.val * e) * ((U : R) - (U : R) * f * (U : R)) * (e * a.val) := by
            rw [hu'_def]; noncomm_ring
        _ = a.val * ((U : R) - (U : R) * f * (U : R)) * a.val := by rw [hae, hea]
    rw [step]
    have expand : a.val * ((U : R) - (U : R) * f * (U : R)) * a.val
        = a.val * (U : R) * a.val - (a.val * (U : R) * f) * ((U : R) * a.val) := by noncomm_ring
    rw [expand, F2, F3, zero_mul, sub_zero]
  have hff'e : ((1 : R) - f * (U : R)) * e = 1 - f * (U : R) := by
    have h : ((1 : R) - f * (U : R)) * f = 0 := by
      rw [sub_mul, one_mul, F5, sub_self]
    have h' : e = 1 - f := by rw [hf_def]; abel
    rw [h']
    calc (1 - f * (U : R)) * (1 - f) = (1 - f * (U : R)) - (1 - f * (U : R)) * f := by
          noncomm_ring
      _ = 1 - f * (U : R) := by rw [h, sub_zero]
  have hu'v' : u' * v' = e := by
    have hu'_eq : u' = e * (U : R) * (1 - f * (U : R)) * e := by
      rw [hu'_def]; noncomm_ring
    calc u' * v' = e * (U : R) * (1 - f * (U : R)) * e * (e * V * e) := by rw [hu'_eq, hv'_def]
      _ = e * (U : R) * (1 - f * (U : R)) * (e * e) * V * e := by noncomm_ring
      _ = e * (U : R) * (1 - f * (U : R)) * e * V * e := by rw [hee]
      _ = e * (U : R) * ((1 - f * (U : R)) * e) * V * e := by noncomm_ring
      _ = e * (U : R) * (1 - f * (U : R)) * V * e := by rw [hff'e]
      _ = e * (U : R) * V * e - e * (U : R) * (f * (U : R)) * V * e := by noncomm_ring
      _ = e * ((U : R) * V) * e - e * (U : R) * f * ((U : R) * V) * e := by noncomm_ring
      _ = e * (1 : R) * e - e * (U : R) * f * (1 : R) * e := by rw [hUV]
      _ = e * e - e * (U : R) * (f * e) := by noncomm_ring
      _ = e * e - 0 := by rw [hfe, mul_zero]
      _ = e - 0 := by rw [hee]
      _ = e := by rw [sub_zero]
  have hef'e : e * ((1 : R) - (U : R) * f) = 1 - (U : R) * f := by
    have h : f * ((1 : R) - (U : R) * f) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, F5, sub_self]
    have h' : e = 1 - f := by rw [hf_def]; abel
    rw [h']
    calc (1 - f) * (1 - (U : R) * f) = (1 - (U : R) * f) - f * (1 - (U : R) * f) := by
          noncomm_ring
      _ = 1 - (U : R) * f := by rw [h, sub_zero]
  have hv'u' : v' * u' = e := by
    have hu'_eq : u' = e * (1 - (U : R) * f) * (U : R) * e := by
      rw [hu'_def]; noncomm_ring
    calc v' * u' = (e * V * e) * (e * (1 - (U : R) * f) * (U : R) * e) := by
          rw [hv'_def, hu'_eq]
      _ = e * V * (e * e) * (1 - (U : R) * f) * (U : R) * e := by noncomm_ring
      _ = e * V * e * (1 - (U : R) * f) * (U : R) * e := by rw [hee]
      _ = e * (V * e) * (1 - (U : R) * f) * (U : R) * e := by noncomm_ring
      _ = e * V * (e * (1 - (U : R) * f)) * (U : R) * e := by noncomm_ring
      _ = e * V * (1 - (U : R) * f) * (U : R) * e := by rw [hef'e]
      _ = e * V * (U : R) * e - e * V * ((U : R) * f) * (U : R) * e := by noncomm_ring
      _ = e * (V * (U : R)) * e - e * (V * (U : R)) * f * (U : R) * e := by noncomm_ring
      _ = e * (1 : R) * e - e * (1 : R) * f * (U : R) * e := by rw [hVU]
      _ = e * e - (e * f) * (U : R) * e := by noncomm_ring
      _ = e * e - 0 := by rw [hef, zero_mul, zero_mul]
      _ = e - 0 := by rw [hee]
      _ = e := by rw [sub_zero]
  have hu'_mem : e * u' = u' ∧ u' * e = u' := by
    constructor
    · rw [hu'_def, ← mul_assoc, ← mul_assoc, hee]
    · rw [hu'_def, mul_assoc, hee]
  have hv'_mem : e * v' = v' ∧ v' * e = v' := by
    constructor
    · rw [hv'_def, ← mul_assoc, ← mul_assoc, hee]
    · rw [hv'_def, mul_assoc, hee]
  refine ⟨⟨⟨u', (Subsemigroup.mem_corner_iff he).mpr hu'_mem⟩,
      ⟨v', (Subsemigroup.mem_corner_iff he).mpr hv'_mem⟩,
      Subtype.ext hu'v', Subtype.ext hv'u'⟩, ?_⟩
  exact Subtype.ext hau'a.symm

/-- **The full-idempotent corner.** Free specialization of `MP_7_P_13` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_13 : MP_8 P_13 := MP_8_of_MP_7 MP_7_P_13

/-- **Unit regularity is a Morita invariant.** A free consequence of `MP_2_P_13`/`MP_8_P_13` via
`DartLean.Morita`'s generic `MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33): every ring Morita
equivalent to `R` is a full idempotent corner `e Mₙ(R) e`. -/
@[dart_metaproperty]
theorem MP_1_P_13 : MP_1 P_13 := MP_1_of_MP_2_and_MP_8 MP_2_P_13 MP_8_P_13

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000013`).

Two steps.  (1) Unit regularity of `R` gives von Neumann regularity of `R`, hence of `Z(R)` by
`isVonNeumannRegular_center` (`DartLean/Slop/Regular/VonNeumannRegular.lean`).  (2) **A commutative von
Neumann regular ring is unit regular**: given `x = x * y * x`, replace `y` by the reflexive
generalised inverse `c = y * x * y` and set `e = x * c = x * y` (idempotent).  Then
`u = c + 1 - e` is a unit with inverse `v = x + 1 - e`, and `x = x * u * x`.  All three identities
are polynomial consequences of `x * y * x = x` in the commutative ring `Z(R)`, so
`linear_combination` discharges them; the explicit cofactors are `-(y - 1) ^ 2` for
`u * v = 1` / `v * u = 1` and `x - x * y - 1` for `x = x * u * x`. -/
@[dart_metaproperty]
theorem MP_10_P_13 : MP_10 P_13 := by
  dsimp [MP_10, P_13, RingProperty.left]
  intro R _ h
  have hreg : IsVonNeumannRegular R := by
    intro a
    obtain ⟨u, hu⟩ := h a
    exact ⟨(u : R), hu⟩
  have hZ := isVonNeumannRegular_center hreg
  intro x
  obtain ⟨y, hy⟩ := hZ x
  have h1 : x * y * x = x := hy.symm
  refine ⟨⟨y * x * y + 1 - x * y, x + 1 - x * y, ?_, ?_⟩, ?_⟩
  · linear_combination (-(y - 1) ^ 2) * h1
  · linear_combination (-(y - 1) ^ 2) * h1
  · linear_combination (x - x * y - 1) * h1

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000013`).

Unit regularity implies von Neumann regularity (forget that the weak inverse is a unit), so for a
commutative `R` the structure map `R → Localization S` is *surjective*
(`surjective_algebraMap_localization_of_isVonNeumannRegular`,
`DartLean/Slop/RingProperties/P_14/Meta.lean`), and unit regularity passes to surjective images
(`IsUnitRegular.surjective`, `DartLean/Slop/Regular/StableRange.lean`) — the same route as `MP_4_P_13`.
Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 4. -/
@[dart_metaproperty]
theorem MP_9_P_13 : MP_9 P_13 := by
  dsimp [MP_9, P_13, RingProperty.left]
  intro R _ S _ h
  have hur : IsUnitRegular R := h
  have hreg : IsVonNeumannRegular R := by
    intro a
    obtain ⟨u, hu⟩ := h a
    exact ⟨(u : R), hu⟩
  exact hur.surjective (algebraMap R (Localization S))
    (surjective_algebraMap_localization_of_isVonNeumannRegular hreg S)

/-- **Unit regularity is a local property** (for commutative rings).  DART-unrecorded
(`METAPROP_000011` has no record for `PROP_000013`).

Two steps, both already available:

* forgetting that the weak inverse is a unit turns the hypothesis into "`R_𝔭` is von Neumann
  regular for every prime `𝔭`", so `MP_11_P_14` (`P_14/Meta.lean`) gives
  `IsVonNeumannRegular R`;
* a **commutative** von Neumann regular ring is unit regular — the explicit construction reused
  verbatim from `MP_10_P_13` above: replace the weak inverse `y` by the reflexive generalised
  inverse `c = y * x * y` and take `u = c + 1 - x * y`, whose inverse is `v = x + 1 - x * y`.

Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 4 (a commutative von Neumann regular ring is
unit regular). -/
@[dart_metaproperty]
theorem MP_11_P_13 : MP_11 P_13 := by
  dsimp [MP_11, P_13, RingProperty.left]
  intro R _ _ H
  have hreg : IsVonNeumannRegular R := by
    refine MP_11_P_14 ?_
    intro 𝔭 h𝔭 a
    obtain ⟨u, hu⟩ := @H 𝔭 h𝔭 a
    exact ⟨(u : Localization.AtPrime 𝔭), hu⟩
  intro x
  obtain ⟨y, hy⟩ := hreg x
  have h1 : x * y * x = x := hy.symm
  refine ⟨⟨y * x * y + 1 - x * y, x + 1 - x * y, ?_, ?_⟩, ?_⟩
  · linear_combination (-(y - 1) ^ 2) * h1
  · linear_combination (-(y - 1) ^ 2) * h1
  · linear_combination (x - x * y - 1) * h1

/-! ### `MP_13` (adic completion) is **TRUE** for `P_13` -/

/-- **`MP_13` is TRUE for `P_13` (unit regular).**  DART-unrecorded.  Unit regular implies von
Neumann regular, so the completion is `R ⧸ I` (`MP_13_of_MP_4_of_vnr`), and `MP_4_P_13`. -/
@[dart_metaproperty]
theorem MP_13_P_13 : MP_13 P_13 :=
  DartLean.MP_13_of_MP_4_of_vnr MP_4_P_13 fun hA x => by
    obtain ⟨u, hu⟩ := hA x
    exact ⟨u, hu⟩

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_13` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_13 : MP_16 P_13 := by
  refine ⟨{.all (.ex (.ex (.eqs {X 1 * X 2 - 1, X 2 * X 1 - 1, X 0 * X 1 * X 0 - X 0})))},
    fun {R} _ _ ↦ ?_⟩
  have key : P_13.left R ↔
      ∀ x : R, ∃ u w, u * w = 1 ∧ w * u = 1 ∧ x * u * x = x := by
    change (∀ x : R, ∃ u : Rˣ, x = x * u * x) ↔ _
    refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
    · obtain ⟨u, hu⟩ := h x
      exact ⟨u, ↑u⁻¹, u.mul_inv, u.inv_mul, hu.symm⟩
    · obtain ⟨u, w, h1, h2, h3⟩ := h x
      exact ⟨⟨u, w, h1, h2⟩, h3.symm⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
