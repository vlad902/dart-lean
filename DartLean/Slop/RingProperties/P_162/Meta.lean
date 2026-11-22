module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesOpposite

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_162` ("anti-automorphic")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000162`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000162`).

Degenerate: *every* commutative ring admits an anti-automorphism (the identity,
`RingEquiv.toOpposite`), and the center of any ring is commutative, so the hypothesis on `R` is
never used. -/
theorem P_162_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_162 R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨RingEquiv.toOpposite R⟩

@[dart_metaproperty]
theorem MP_10_P_162 : MP_10 P_162 :=
  MP_10_of_forall_isMulCommutative P_162 P_162_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000162`).

Degenerate, exactly as `MP_10_P_162` above: every commutative ring is anti-automorphic, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_162 : MP_9 P_162 :=
  MP_9_of_forall_isMulCommutative P_162 P_162_of_isMulCommutative

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused (`P_162_of_isMulCommutative`). (`MP_13` is now
stated for noncommutative completions and is **refuted**: `not_MP_13_P_162` in
`MetaRefutations.lean`.) -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000162`).  Degenerate, exactly as `MP_9_P_162`/`MP_10_P_162`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_162 : MP_11 P_162 :=
  MP_11_of_forall_isMulCommutative P_162 P_162_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000162`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_162 : MP_15 P_162 :=
  MP_15_of_forall_isMulCommutative P_162 P_162_of_isMulCommutative

/-! ### Products (`MP_5`, `MP_6`) -/

/-- **The opposite of a product is the product of the opposites.**  Everything is definitional: `MulOpposite`'s
multiplication is *defined* by `op a * op b = op (b * a)`, which is exactly what the coordinatewise
`op` has to intertwine. -/
def piMulOppositeRingEquiv {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] :
    (∀ i, R i)ᵐᵒᵖ ≃+* ∀ i, (R i)ᵐᵒᵖ where
  toFun x i := MulOpposite.op (x.unop i)
  invFun y := MulOpposite.op fun i => (y i).unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **Arbitrary products.**  DART-unrecorded (`METAPROP_000006` has no record for `PROP_000162`).  (Equational-identity family.)

"Anti-automorphic" is `Nonempty (R ≃+* Rᵐᵒᵖ)`, an *existential* condition, but the witness is
chosen **one coordinate at a time** with no interaction between coordinates — the same
pairwise/coordinatewise-choice pattern as `MP_6_P_94` (Ore sets).  Pick `φ i : R i ≃+* (R i)ᵐᵒᵖ`
for each `i` with `Classical.choice`, assemble with `RingEquiv.piCongrRight` into
`∏ R i ≃+* ∏ (R i)ᵐᵒᵖ`, and transport along `piMulOppositeRingEquiv`.  Only `Classical.choice` is
used, never finiteness of the index type. -/
@[dart_metaproperty]
theorem MP_6_P_162 : MP_6.{u} P_162 := by
  dsimp [MP_6, P_162, RingProperty.left]
  intro ι _ R _ h
  exact ⟨(RingEquiv.piCongrRight fun i => Classical.choice (h i)).trans
    (piMulOppositeRingEquiv R).symm⟩

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000162`) —
immediate from the stronger `MP_6_P_162`. -/
@[dart_metaproperty]
theorem MP_5_P_162 : MP_5.{u} P_162 := MP_5_of_MP_6 MP_6_P_162

/-! ### Matrix rings (`MP_2`) — **TRUE** -/

/-- **Matrix rings.**  DART-unrecorded (`METAPROP_000002` has no record for `PROP_000162`).

The **conjugate transpose**: an anti-automorphism `σ : R ≃+* Rᵐᵒᵖ` is applied entrywise and the
result transposed, `A ↦ σ(A)ᵀ`.  Transposition alone is *not* multiplicative for a noncommutative
`R` — `(AB)ᵀ ≠ BᵀAᵀ` there — but it is exactly a ring isomorphism
`Mₙ(Rᵐᵒᵖ) ≃+* Mₙ(R)ᵐᵒᵖ` (Mathlib's `RingEquiv.mopMatrix`, from
`((AB)ᵀ)ᵢⱼ = ∑ₖ Bₖᵢ Aⱼₖ`, the entry formula for the *opposite* product), which is precisely the
half that composes with `σ.mapMatrix : Mₙ(R) ≃+* Mₙ(Rᵐᵒᵖ)` to give what is wanted.

Standard: "if `R` admits an anti-automorphism, so does `Mₙ(R)`, by `A ↦ σ(A)ᵀ`" — Knus, Merkurjev,
Rost, Tignol, *The Book of Involutions*, AMS Colloq. Publ. **44**, §2.A (the transpose involution
on `Mₙ(F)` and its twist by an anti-automorphism of the coefficient ring). -/
@[dart_metaproperty]
theorem MP_2_P_162 : MP_2.{u} P_162 := by
  dsimp [MP_2, P_162, RingProperty.left]
  intro R _ n _ h
  obtain ⟨σ⟩ := h
  exact ⟨σ.mapMatrix.trans RingEquiv.mopMatrix⟩

/-! ## Polynomial and power series rings

**DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` has no record for `PROP_000162`).**

Both true, and for the obvious reason: an anti-automorphism acts coefficientwise, `X` being
central.  The plumbing is `DartLean/Slop/Polynomial/PolynomialPowerSeriesOpposite.lean`: composing the
coefficientwise `polyCongr ψ : R[X] ≃+* Rᵐᵒᵖ[X]` with Mathlib's `Polynomial.opRingEquiv`
gives `R[X] ≃+* R[X]ᵐᵒᵖ`, and likewise for power series once the missing
`powerSeriesOpRingEquiv : R⟦X⟧ᵐᵒᵖ ≃+* Rᵐᵒᵖ⟦X⟧` is supplied (its only content is the
antidiagonal swap `Finset.Nat.sum_antidiagonal_swap`). -/

/-- **Polynomial rings.**  DART-unrecorded.
An anti-automorphism of `R` extends coefficientwise to one of `R[X]`. -/
@[dart_metaproperty]
theorem MP_12_P_162 : MP_12 P_162 := by
  dsimp [MP_12, P_162, RingProperty.left]
  rintro R _ ⟨ψ⟩
  exact ⟨polyOpCongr ψ⟩

/-- **Power series rings.**  DART-unrecorded.
An anti-automorphism of `R` extends coefficientwise to one of `R⟦X⟧`. -/
@[dart_metaproperty]
theorem MP_14_P_162 : MP_14 P_162 := by
  dsimp [MP_14, P_162, RingProperty.left]
  rintro R _ ⟨ψ⟩
  exact ⟨powerSeriesOpCongr ψ⟩

end DartLean
