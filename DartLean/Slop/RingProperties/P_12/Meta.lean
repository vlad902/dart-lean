module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_12.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.RingProperties.P_14.Meta
public import DartLean.Slop.RingProperties.P_10.Meta

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_12` (strongly regular: von Neumann regular + reduced)

DART records `PROP_000012` as stable under arbitrary products (`MP_6`), with `MP_5` (finite
products) a free specialization via the generic `MP_5_of_MP_6` bridge. Both conjuncts making up
`P_12` are already known to transfer to arbitrary products for entirely elementary reasons:
regularity is witnessed componentwise (choice picks a weak inverse in each factor independently,
no finiteness needed), and Mathlib already has a general instance for reducedness of an arbitrary
(dependent) product, `instIsReducedForall`. -/

/-- **Arbitrary products.** A weak inverse for `x : Π i, R i` is assembled componentwise from a
weak inverse in each factor (no finiteness of the index type needed at all): if `x i = x i * y i
* x i` for every `i`, then `x = x * y * x` holds in the product ring since multiplication there is
defined pointwise. Reducedness of the product is `instIsReducedForall`, already in Mathlib. -/
@[dart_metaproperty]
theorem MP_6_P_12 : MP_6 P_12 := by
  dsimp [MP_6, P_12, RingProperty.left]
  intro ι _ R _ hR
  refine ⟨fun x => ?_, ?_⟩
  · choose y hy using fun i => (hR i).1 (x i)
    exact ⟨y, funext fun i => hy i⟩
  · have : ∀ i, IsReduced (R i) := fun i => (hR i).2
    infer_instance

@[dart_metaproperty]
theorem MP_5_P_12 : MP_5 P_12 := MP_5_of_MP_6 MP_6_P_12

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000012`).

Both conjuncts pass to the center separately: von Neumann regularity by
`isVonNeumannRegular_center` (`DartLean/Slop/Regular/VonNeumannRegular.lean`, the classical "the center of
a regular ring is regular"), and reducedness because `Z(R)` is a subring of `R` and nilpotency is
detected on the coercion. -/
@[dart_metaproperty]
theorem MP_10_P_12 : MP_10 P_12 := by
  dsimp [MP_10, P_12, RingProperty.left]
  rintro R _ ⟨hreg, hred⟩
  refine ⟨isVonNeumannRegular_center hreg, ⟨?_⟩⟩
  rintro x ⟨n, hn⟩
  have : (x : R) ^ n = 0 := by
    have := congrArg Subtype.val hn
    simpa using this
  exact Subtype.ext (by simpa using hred.eq_zero (x : R) ⟨n, this⟩)

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000012`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_12` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_12 : MP_7 P_12 := by
  dsimp [MP_7, P_12, RingProperty.left]
  intro R _ e he h
  obtain ⟨hreg, hred⟩ := h
  refine ⟨Corner.isVonNeumannRegular he hreg, ⟨fun q hq ↦ ?_⟩⟩
  exact hred.eq_zero q.val ((Corner.isNilpotent_coe_iff he).2 hq) |> Corner.val_inj he

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000012`).

Both halves transfer to an arbitrary corner.  Regularity is `Corner.isVonNeumannRegular`
(`DartLean/Slop/Matrix/Corner.lean`); reducedness is immediate because nilpotence in `eRe` is nilpotence
in `R` (`Corner.isNilpotent_coe_iff`).  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_12 : MP_8 P_12 := MP_8_of_MP_7 MP_7_P_12

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000012`).

Both halves localize with no hypotheses whatsoever.  Regularity is `MP_9_P_14`
(`DartLean/Slop/RingProperties/P_14/Meta.lean`): a localization of a commutative regular ring is a
*surjective image* of it, because `s = s * x * s` makes `x` the inverse of `s` once `s` is
inverted.  Reducedness is Mathlib's `IsReduced (Localization M)` instance
(`isReduced_localizationPreserves`).  Goodearl, *Von Neumann Regular Rings*, 2nd ed., Ch. 3
(strongly regular = regular + reduced in the commutative case). -/
@[dart_metaproperty]
theorem MP_9_P_12 : MP_9 P_12 := by
  dsimp [MP_9, P_12, RingProperty.left]
  intro R _ S _ h
  have hred := h.2
  exact ⟨MP_9_P_14 S h.1, inferInstance⟩

/-! ## `MP_15` (finitely generated algebras) is **FALSE** for `P_12` — derived by the closure

DART-unrecorded (`METAPROP_000015` has no record for `PROP_000012`).

**Rule I.** `MP_15` is *strictly stronger* than `MP_12` and `MP_4` restricted to commutative
rings: both `R[X]` and every quotient `R ⧸ I` are finite-type `R`-algebras (and `MP_15`, unlike
`MP_4`, has no properness hypothesis on `I`). So any **commutative** counterexample to either
metaproperty is automatically a counterexample to `MP_15`.  DART records `METAPROP_000012` (polynomial rings) **false** for
`PROP_000012`, with a commutative witness available.

**Witness: `k` any field, `A = k[X]`.**  `A` is a finite-type `k`-algebra, and `k` is strongly
regular (a field is von Neumann regular and reduced).  But `X` has no quasi-inverse: `X = X * a * X
= a * X²` is impossible by degree, so `IsVonNeumannRegular A` fails.  (Ring-theoretically:
`P_12` forces Krull dimension `0`, and `dim k[X] = 1`.)

Generic machinery: `DartLean/Slop/Framework/FiniteTypeMetaProperty.lean` (`not_MP_15_of_polynomial`,
`not_MP_15_of_quotient`, `not_MP_15_of_fails_on_subsingleton`). -/

/-- **Strong regularity is a local property.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000012`).

`P_12` is the conjunction `IsVonNeumannRegular ∧ IsReduced`, and both conjuncts are `Spec`-local:
`MP_11_P_14` (`P_14/Meta.lean`, via `(a) = (a²)` checked stalkwise) and `MP_11_P_10`
(`P_10/Meta.lean`, Mathlib's `isReduced_ofLocalizationMaximal`).  For commutative rings the second
conjunct is anyway implied by the first (`isReduced_of_mul_comm_of_vonNeumannRegular`), but it is
cheaper to transport both. -/
@[dart_metaproperty]
theorem MP_11_P_12 : MP_11 P_12 := by
  dsimp [MP_11, P_12, RingProperty.left]
  intro R _ _ H
  refine ⟨MP_11_P_14 ?_, MP_11_P_10 ?_⟩
  · intro 𝔭 h𝔭
    exact (@H 𝔭 h𝔭).1
  · intro 𝔭 h𝔭
    exact (@H 𝔭 h𝔭).2

/-! ### Quotient rings (`MP_4`)

The two conjuncts of `P_12` behave very differently under quotients.  Von Neumann regularity is
transparently quotient-closed (`MP_4_P_14`: push a quasi-inverse through the surjection), but
reducedness is **not** a quotient-closed property on its own (`ℤ ↠ ℤ/4`).  What saves `P_12` is
the classical *one-equation* form of strong regularity,

  `R` strongly regular  ⟺  `∀ a, ∃ y, a = a * a * y`,

which is again purely equational, hence passes to any surjective image — and which forces
reducedness all by itself, since iterating it gives `a = aⁿ⁺¹ yⁿ` for every `n`.  This is the
standard argument (Goodearl, *Von Neumann Regular Rings*, Thm. 3.5; Lam, *A First Course in
Noncommutative Rings*, Ex. 12.6). -/

/-- **Strong regularity in its classical one-equation form**, the direction we need.

Given a quasi-inverse `a = a * y * a`, the element `e := a * y` is idempotent, hence *central*
because `R` is reduced (`IsIdempotentElem.mul_comm_of_isReduced`), and therefore
`a = a * y * a = a * (a * y) = a * a * y`. -/
theorem exists_mul_self_mul_of_P_12 {R : Type u} [Ring R] (h : P_12 R) (a : R) :
    ∃ y : R, a = a * a * y := by
  obtain ⟨hreg, hred⟩ := h
  have : IsReduced R := hred
  obtain ⟨y, hy⟩ := hreg a
  refine ⟨y, ?_⟩
  have he : IsIdempotentElem (a * y) := by
    unfold IsIdempotentElem
    calc a * y * (a * y) = a * y * a * y := by noncomm_ring
      _ = a * y := by rw [← hy]
  calc a = a * y * a := hy
    _ = a * (a * y) := IsIdempotentElem.mul_comm_of_isReduced he a
    _ = a * a * y := by noncomm_ring

/-- **The one-equation form forces reducedness.**  From `a = a * a * y` one gets
`a ^ (k+1) = a ^ (k+2) * y` by multiplying on the left by `a ^ k`, hence `a = a ^ (k+1) * y ^ k`
for every `k` by induction; so `a ^ n = 0` collapses `a` to `0`. -/
theorem isReduced_of_exists_mul_self_mul {A : Type*} [Ring A]
    (h : ∀ a : A, ∃ y : A, a = a * a * y) : IsReduced A := by
  constructor
  rintro a ⟨n, hn⟩
  obtain ⟨y, hy⟩ := h a
  have hstep : ∀ k : ℕ, a ^ (k + 1) = a ^ (k + 2) * y := by
    intro k
    calc a ^ (k + 1) = a ^ k * a := by rw [pow_succ]
      _ = a ^ k * (a * a * y) := by rw [← hy]
      _ = a ^ (k + 2) * y := by rw [pow_add]; noncomm_ring
  have key : ∀ k : ℕ, a = a ^ (k + 1) * y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      calc a = a ^ (m + 1) * y ^ m := ih
        _ = a ^ (m + 2) * y * y ^ m := by rw [← hstep m]
        _ = a ^ (m + 1 + 1) * y ^ (m + 1) := by rw [mul_assoc, ← pow_succ']
  match n, hn with
  | 0, hn =>
    have h10 : (1 : A) = 0 := by simpa using hn
    calc a = a * 1 := (mul_one a).symm
      _ = 0 := by rw [h10, mul_zero]
  | (m + 1), hn => rw [key m, hn, zero_mul]

/-- **Quotients.**  DART-unrecorded (`METAPROP_000004` has no record for `PROP_000012`).

See the section docstring: von Neumann regularity descends exactly as in `MP_4_P_14`, and
reducedness of the quotient comes from the equational characterization
`∀ a, ∃ y, a = a * a * y` (`exists_mul_self_mul_of_P_12`), which the surjection carries along and
which implies `IsReduced` outright (`isReduced_of_exists_mul_self_mul`).  `I ≠ ⊤` is never used —
the zero ring is strongly regular — so this is an unconditional upgrade over DART's `MP_4`
wording. -/
@[dart_metaproperty]
theorem MP_4_P_12 : MP_4 P_12 := by
  dsimp [MP_4, P_12, RingProperty.left]
  intro R _ I _ h
  have hq : ∀ z : I.ringCon.Quotient, ∃ w, z = z * z * w := by
    intro z
    obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective z
    obtain ⟨y, hy⟩ := exists_mul_self_mul_of_P_12 h a
    exact ⟨I.ringCon.mk' y, by rw [← map_mul, ← map_mul, ← hy]⟩
  refine ⟨fun z => ?_, isReduced_of_exists_mul_self_mul hq⟩
  obtain ⟨a, rfl⟩ := I.ringCon.mk'_surjective z
  obtain ⟨y, hy⟩ := h.1 a
  exact ⟨I.ringCon.mk' y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-! ### `MP_13` (adic completion) is **TRUE** for `P_12` -/

/-- **`MP_13` is TRUE for `P_12` (strongly regular).**  DART-unrecorded.  Von Neumann regular,
so the completion is `R ⧸ I` (`MP_13_of_MP_4_of_vnr`), and `MP_4_P_12`. -/
@[dart_metaproperty]
theorem MP_13_P_12 : MP_13 P_12 :=
  DartLean.MP_13_of_MP_4_of_vnr MP_4_P_12 fun hA => hA.1

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_12` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_12 : MP_16 P_12 := by
  refine ⟨{.all (.ex (.eqs {X 0 * X 1 * X 0 - X 0, X 0 * X 0 * X 1 - X 0}))}, fun {R} _ _ ↦ ?_⟩
  have key : P_12.left R ↔
      ∀ a : R, ∃ y, a * y * a = a ∧ a * a * y = a := by
    change IsVonNeumannRegular R ∧ IsReduced R ↔ _
    constructor
    · rintro ⟨hreg, hred⟩ a
      obtain ⟨y, hy⟩ := hreg a
      have he : IsIdempotentElem (a * y) := by
        unfold IsIdempotentElem
        calc a * y * (a * y) = a * y * a * y := by noncomm_ring
          _ = a * y := by rw [← hy]
      refine ⟨y, hy.symm, ?_⟩
      calc a * a * y = a * (a * y) := mul_assoc _ _ _
        _ = a * y * a := (IsIdempotentElem.mul_comm_of_isReduced he a).symm
        _ = a := hy.symm
    · intro h
      exact ⟨fun a ↦ (h a).imp fun _ hy ↦ hy.1.symm,
        isReduced_of_exists_mul_self_mul fun a ↦ (h a).imp fun _ hy ↦ hy.2.symm⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
