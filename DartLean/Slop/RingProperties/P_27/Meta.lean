module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.Regular.StableRangeMatrix
public import DartLean.Slop.PowerSeries.PowerSeriesRegular


@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_27` (stable range 1)

DART records `MP_1` (Morita), `MP_2` (matrix rings — Vaserstein's `sr(Mₙ(R)) = 1`, proved in
`DartLean/Slop/Regular/StableRangeMatrix.lean`; `MP_1` is free from it via `DartLean.Morita`'s
`MP_1_of_MP_2_and_MP_8` bridge), `MP_5`/`MP_6` (finite/arbitrary products, the former
via the generic `MP_5_of_MP_6` bridge), `MP_7`/`MP_8` (corner rings `eRe`, the full-idempotent case
via the generic `MP_8_of_MP_7` bridge from the stronger unconditional `MP_7`).

* `MP_6_P_27` is a direct elementwise argument: apply the stable-range-1 condition of each factor
  and assemble the correcting coefficients and unit witnesses componentwise (mirroring
  `isClean_pi`/`isUnitRegular_pi` in `DartLean/Slop/Regular/StableRange.lean`).
* `MP_7_P_27` (**any** idempotent `e`, no fullness needed) is an elementary "extend by the identity
  outside the corner" argument: given `ξ * α + β = 1` in `eRe`, apply stable range 1 of `R` to
  `(ξ + f) * (α + f) + β = 1` (`f := 1 - e`) to get a unit `U` of `R` with
  `(α + f) + y * β = U`. Since `α, β ∈ eRe`, one checks `U * f = f`, and the general fact
  `hcorner_unit` below shows this alone makes `e * U * e` a unit of `eRe` (inverse `e * U⁻¹ * e`) —
  no need to track `U`'s behavior on the rest of the Peirce decomposition. The correcting
  coefficient for `eRe` is `e * y * e`.
-/

/-- **Matrix rings `Mₙ(R)`, `n > 0`, over a stable-range-1 ring.**

This is the `sr(R) = 1` case of Vaserstein's theorem `sr(Mₙ(R)) = ⌈(sr(R) − 1)/n⌉ + 1`
(L. N. Vaserstein, *Stable rank of rings and dimensionality of topological spaces*,
Funct. Anal. Appl. **5** (1971), 102–110, Theorem 3), proved in
`DartLean/Slop/Regular/StableRangeMatrix.lean` by following Vaserstein's own reduction to his
Theorem 3′ (the stable range condition for rectangular unimodular matrices).  Unlike `MP_7`/`MP_8`
(corners) there is no elementwise argument: the proof is an induction on the rank of the free left
module `Rᵏ`, each step splitting off a free rank-one summand.  Since `MP_8_P_27` is also proved,
`MP_1_P_27` (Morita invariance) now follows too. -/
@[dart_metaproperty]
theorem MP_2_P_27 : MP_2 P_27 := by
  dsimp [MP_2, RingProperty.left]
  intro R _ n _ hR
  exact VasersteinMatrix.isStableRange1_matrix hR n

/-- **Arbitrary products of stable-range-1 rings have stable range 1.** Apply the hypothesis
componentwise to get correcting coefficients `y i`, then assemble the resulting unit witnesses into
a single `IsUnit` of the product (mirroring `isClean_pi`/`isUnitRegular_pi`). -/
@[dart_metaproperty]
theorem MP_6_P_27 : MP_6 P_27 := by
  dsimp [MP_6, RingProperty.left]
  intro ι _ R _ hR α β ξ hξαβ
  have hR' : ∀ i, IsStableRange1 (R i) := fun i => hR i
  have hξαβ' : ∀ i, ξ i * α i + β i = 1 := fun i => congrFun hξαβ i
  choose y hy using fun i => hR' i (α i) (β i) (ξ i) (hξαβ' i)
  have hex : ∀ i, ∃ v : R i, (α i + y i * β i) * v = 1 ∧ v * (α i + y i * β i) = 1 := by
    intro i
    obtain ⟨U, hU⟩ := hy i
    exact ⟨((U⁻¹ : (R i)ˣ) : R i), by rw [← hU]; exact U.mul_inv, by rw [← hU]; exact U.inv_mul⟩
  choose v hv1 hv2 using hex
  refine ⟨y, ⟨⟨α + y * β, v, ?_, ?_⟩, rfl⟩⟩
  · funext i; exact hv1 i
  · funext i; exact hv2 i

@[dart_metaproperty]
theorem MP_5_P_27 : MP_5 P_27 := MP_5_of_MP_6 MP_6_P_27

/-- **Quotients of stable-range-1 rings have stable range 1** — `sr(R ⧸ I) ≤ sr(R)`, the `sr = 1`
case of Vaserstein, *Stable rank of rings and dimensionality of topological spaces*, Funct. Anal.
Appl. **5** (1971) 102–110, Theorem 4 (also Lam, *A crash course on stable range, cancellation,
substitution and exchange*, J. Algebra Appl. **3** (2004), §2).

**The proof** is the `MP_4_P_23` trick: lift `ā` and `x̄` arbitrarily, but take the *exact*
preimage `b := 1 − x·a` of `b̄` — legitimate because `x̄ā + b̄ = 1` — so that `x·a + b = 1` holds on
the nose upstairs.  Stable range `1` of `R` supplies `y` with `a + y·b` a unit, and ring
homomorphisms preserve units.  `MP_4`'s hypothesis `I ≠ ⊤` is never used. -/
@[dart_metaproperty]
theorem MP_4_P_27 : MP_4 P_27 := by
  dsimp [MP_4, P_27, RingProperty.left]
  intro R _ I _ hR α β ξ hξ
  obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective α
  obtain ⟨x, rfl⟩ := I.ringCon.mk'_surjective ξ
  set b : R := 1 - x * a with hbdef
  have hb : I.ringCon.mk' b = β := by
    rw [hbdef, map_sub, map_one, map_mul]
    exact (eq_sub_of_add_eq' hξ).symm
  have hxab : x * a + b = 1 := by rw [hbdef]; abel
  obtain ⟨y, hy⟩ := hR a b x hxab
  refine ⟨I.ringCon.mk' y, ?_⟩
  rw [← hb, ← map_mul, ← map_add]
  exact hy.map I.ringCon.mk'

/-- **General fact**: if `U : Rˣ` satisfies `(U : R) * f = f` (for `f` an idempotent), then
`e * U * e` is a unit of `he.Corner` with inverse `e * U⁻¹ * e` — for `he : IsIdempotentElem e`
with `f = 1 - e`. This is the computational core of `MP_7_P_27`: no properties of `U` beyond
`U * f = f` (equivalently, `U` fixes the complementary Peirce corner) are used. -/
private theorem hcorner_unit {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    (U : Rˣ) (hUf : (U : R) * (1 - e) = 1 - e) : IsUnit (Corner.proj he (U : R)) := by
  have hee : e * e = e := he.eq
  set f : R := 1 - e with hf_def
  have hef : e * f = 0 := by rw [hf_def, mul_sub, mul_one, hee, sub_self]
  have he_eq : e = 1 - f := by rw [hf_def]; abel
  set V : R := ((U⁻¹ : Rˣ) : R) with hV_def
  have hUV : (U : R) * V = 1 := U.mul_inv
  have hVU : V * (U : R) = 1 := U.inv_mul
  have hVf : V * f = f := by
    have h1 : V * ((U : R) * f) = f := by rw [← mul_assoc, hVU, one_mul]
    rwa [hUf] at h1
  have hUe : (U : R) * e = (U : R) - f := by rw [he_eq, mul_sub, mul_one, hUf]
  have hVe : V * e = V - f := by rw [he_eq, mul_sub, mul_one, hVf]
  refine ⟨⟨Corner.proj he (U : R), Corner.proj he V, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change e * (U : R) * e * (e * V * e) = e
    calc e * (U : R) * e * (e * V * e)
        = e * (U : R) * (e * e) * V * e := by noncomm_ring
      _ = e * (U : R) * e * V * e := by rw [hee]
      _ = e * ((U : R) * e) * V * e := by noncomm_ring
      _ = e * ((U : R) - f) * V * e := by rw [hUe]
      _ = e * (U : R) * V * e - e * f * V * e := by noncomm_ring
      _ = e * ((U : R) * V) * e - e * f * V * e := by noncomm_ring
      _ = e * (1 : R) * e - e * f * V * e := by rw [hUV]
      _ = e * (1 : R) * e - 0 * V * e := by rw [hef]
      _ = e * e - 0 := by rw [mul_one, zero_mul, zero_mul]
      _ = e - 0 := by rw [hee]
      _ = e := by rw [sub_zero]
  · change e * V * e * (e * (U : R) * e) = e
    calc e * V * e * (e * (U : R) * e)
        = e * V * (e * e) * (U : R) * e := by noncomm_ring
      _ = e * V * e * (U : R) * e := by rw [hee]
      _ = e * (V * e) * (U : R) * e := by noncomm_ring
      _ = e * (V - f) * (U : R) * e := by rw [hVe]
      _ = e * V * (U : R) * e - e * f * (U : R) * e := by noncomm_ring
      _ = e * (V * (U : R)) * e - e * f * (U : R) * e := by noncomm_ring
      _ = e * (1 : R) * e - e * f * (U : R) * e := by rw [hVU]
      _ = e * (1 : R) * e - 0 * (U : R) * e := by rw [hef]
      _ = e * e - 0 := by rw [mul_one, zero_mul, zero_mul]
      _ = e - 0 := by rw [hee]
      _ = e := by rw [sub_zero]

/-- **The corner `eRe` for an arbitrary idempotent `e`** (no fullness needed): a corner of a
stable-range-1 ring has stable range 1.

Given `ξ * α + β = 1` in `eRe`, extend to `(ξ.1 + f) * (α.1 + f) + β.1 = 1` in `R` (`f := 1 - e`) —
the cross terms vanish because `ξ.1, α.1, β.1 ∈ eRe`. Stable range 1 of `R` gives a unit
`U = (α.1 + f) + y * β.1` for some `y`; `U * f = f` follows from `α.1, β.1 ∈ eRe` again, so
`hcorner_unit` makes `e * U * e` a unit of `eRe`, and `e * y * e` is the correcting coefficient. -/
@[dart_metaproperty]
theorem MP_7_P_27 : MP_7 P_27 := by
  dsimp [MP_7, RingProperty.left]
  intro R _ e he hR
  have hsr1 : IsStableRange1 R := hR
  change IsStableRange1 he.Corner
  intro α β ξ hξαβ
  set f : R := 1 - e with hf_def
  have hef : e * f = 0 := by rw [hf_def, mul_sub, mul_one, he.eq, sub_self]
  have hfe : f * e = 0 := by rw [hf_def, sub_mul, one_mul, he.eq, sub_self]
  have hf_idem : f * f = f := he.one_sub.eq
  have heα : e * α.val = α.val := Corner.mul_val he α
  have hαe : α.val * e = α.val := Corner.val_mul he α
  have heβ : e * β.val = β.val := Corner.mul_val he β
  have hβe : β.val * e = β.val := Corner.val_mul he β
  have heξ : e * ξ.val = ξ.val := Corner.mul_val he ξ
  have hξe : ξ.val * e = ξ.val := Corner.val_mul he ξ
  have hαf : α.val * f = 0 := by rw [hf_def, mul_sub, mul_one, hαe, sub_self]
  have hβf : β.val * f = 0 := by rw [hf_def, mul_sub, mul_one, hβe, sub_self]
  have hfα : f * α.val = 0 := by rw [hf_def, sub_mul, one_mul, heα, sub_self]
  have hξf : ξ.val * f = 0 := by rw [hf_def, mul_sub, mul_one, hξe, sub_self]
  have hfξ : f * ξ.val = 0 := by rw [hf_def, sub_mul, one_mul, heξ, sub_self]
  have hX : (ξ.val + f) * (α.val + f) + β.val = 1 := by
    have hone : (1 : he.Corner).val = e := rfl
    have h1 : ξ.val * α.val + β.val = e := by
      have h := congrArg Subtype.val hξαβ
      rwa [hone] at h
    calc (ξ.val + f) * (α.val + f) + β.val
        = ξ.val * α.val + ξ.val * f + f * α.val + f * f + β.val := by noncomm_ring
      _ = ξ.val * α.val + β.val + f := by rw [hξf, hfα, hf_idem]; abel
      _ = 1 := by rw [h1, hf_def]; abel
  obtain ⟨y, hy⟩ := hsr1 (α.val + f) β.val (ξ.val + f) hX
  obtain ⟨U, hU⟩ := hy
  have hUf : (U : R) * f = f := by
    rw [hU]
    calc (α.val + f + y * β.val) * f = α.val * f + f * f + y * (β.val * f) := by noncomm_ring
      _ = f := by rw [hαf, hβf, hf_idem]; noncomm_ring
  refine ⟨Corner.proj he y, ?_⟩
  have hproj_α : e * (α.val + f) * e = α.val := by
    have step : e * (α.val + f) * e = e * α.val * e + e * f * e := by noncomm_ring
    rw [step, heα, hef, zero_mul, hαe, add_zero]
  have hproj_yβ : e * (y * β.val) * e = e * y * β.val := by
    have step : e * (y * β.val) * e = e * y * (β.val * e) := by noncomm_ring
    rw [step, hβe]
  have hkey : α + Corner.proj he y * β = Corner.proj he (U : R) := by
    refine Subtype.ext ?_
    change α.val + e * y * e * β.val = e * (U : R) * e
    rw [hU]
    calc α.val + e * y * e * β.val
        = α.val + e * y * (e * β.val) := by noncomm_ring
      _ = α.val + e * y * β.val := by rw [heβ]
      _ = e * (α.val + f) * e + e * y * β.val := by rw [hproj_α]
      _ = e * (α.val + f) * e + e * (y * β.val) * e := by rw [hproj_yβ]
      _ = e * (α.val + f + y * β.val) * e := by noncomm_ring
  rw [hkey]
  exact hcorner_unit he U hUf

/-- **The full-idempotent corner.** Free specialization of `MP_7_P_27` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_27 : MP_8 P_27 := MP_8_of_MP_7 MP_7_P_27

/-- **Morita invariance.** Derived from `MP_2_P_27`/`MP_8_P_27` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). Stable range 1 is a genuine Morita invariant
(Ara, *Extensions of exchange rings*, J. Algebra 197 (1997), §1). -/
@[dart_metaproperty]
theorem MP_1_P_27 : MP_1 P_27 := MP_1_of_MP_2_and_MP_8 MP_2_P_27 MP_8_P_27


/-! ### Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000027`).

Stable range `1` depends only on `R ⧸ J(R)` (Vaserstein, *Stable rank of rings and dimensionality
of topological spaces*, Funct. Anal. Appl. **5** (1971) 102–110, Thm 2.6: `sr(R) = sr(R ⧸ J(R))`),
and `R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` (`powerSeriesQuotJacobsonEquiv`).  But no such machinery is
needed here: the proof is a two-line constant-coefficient argument.

Given `x * a + b = 1` in `R⟦X⟧`, apply `constantCoeff` to get `x₀ a₀ + b₀ = 1` in `R`; stable
range `1` for `R` supplies `y₀` with `a₀ + y₀ b₀` a unit of `R`; and the **constant** series
`y = C y₀` works, because `constantCoeff (a + C y₀ * b) = a₀ + y₀ b₀` is a unit and a power series
is a unit as soon as its constant coefficient is (`PowerSeries.isUnit_iff_constantCoeff`, valid at
`[Ring R]`).

Contrast `MP_12 P_27`, DART-recorded **false**: `sr(R[X]) ≥ 2` already for `R` a field
(`k[X]` is a PID of Krull dimension 1, `sr(k[X]) = 2`), since `J(R[X])` is nil and carries none of
the information that `(X) ⊆ J(R⟦X⟧)` carries here. -/
open PowerSeries in
@[dart_metaproperty]
theorem MP_14_P_27 : MP_14 P_27 := by
  dsimp [MP_14, P_27, RingProperty.left]
  intro R _ hR a b x hx
  have h : constantCoeff x * constantCoeff a + constantCoeff b = 1 := by
    have := congrArg (constantCoeff (R := R)) hx
    simpa using this
  obtain ⟨y, hy⟩ := hR (constantCoeff a) (constantCoeff b) (constantCoeff x) h
  refine ⟨C y, isUnit_powerSeries_of_constantCoeff ?_⟩
  simpa using hy

/-! ### `MP_13` (adic completion) is **TRUE** for `P_27` -/

/-- **`MP_13` is TRUE for `P_27` (stable range 1).**  DART-unrecorded.  Stable range 1 descends
from `R̂ ⧸ J(R̂)` (`isStableRange1_of_quotient_jacobson`), which is `(R ⧸ I) ⧸ J(R ⧸ I)`
(`NCAdicCompletion.quotJacobsonEquiv`), a quotient of `R` (`MP_4_P_27`, twice). -/
@[dart_metaproperty]
theorem MP_13_P_27 : MP_13 P_27 := by
  intro R _ I _ hI hR
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hQ : P_27.left (R ⧸ I) := NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_27 I hI hR
  obtain ⟨m, hm, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal (R ⧸ I)) bot_ne_top
  have hJ : Ring.jacobson (R ⧸ I) ≠ ⊤ := fun h =>
    hm.ne_top (eq_top_iff.mpr (h ▸ Ring.jacobson_le_of_isMaximal m))
  have hQJ : P_27.left ((R ⧸ I) ⧸ Ring.jacobson (R ⧸ I)) :=
    NCAdicCompletion.left_quotient_of_MP_4 MP_4_P_27 _ hJ hQ
  exact isStableRange1_of_quotient_jacobson
    (P_27.well_defined (NCAdicCompletion.quotJacobsonEquiv I).symm hQJ)

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_27` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_27 : MP_16 P_27 := by
  refine ⟨{.all (.all (.ex (.ex (.eqs {(X 0 + X 2 * (1 - X 1 * X 0)) * X 3 - 1,
    X 3 * (X 0 + X 2 * (1 - X 1 * X 0)) - 1}))))}, fun {R} _ _ ↦ ?_⟩
  have key : P_27.left R ↔
      ∀ a x : R, ∃ y w, (a + y * (1 - x * a)) * w = 1 ∧ w * (a + y * (1 - x * a)) = 1 := by
    change (∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)) ↔ _
    refine ⟨fun h a x ↦ ?_, fun h a b x hab ↦ ?_⟩
    · obtain ⟨y, hy⟩ := h a (1 - x * a) x (by abel)
      obtain ⟨w, h1, h2⟩ := isUnit_iff_exists.mp hy
      exact ⟨y, w, h1, h2⟩
    · obtain rfl : b = 1 - x * a := eq_sub_of_add_eq' hab
      obtain ⟨y, w, h1, h2⟩ := h a x
      exact ⟨y, isUnit_iff_exists.mpr ⟨w, h1, h2⟩⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
