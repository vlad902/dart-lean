module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_152` (Boolean ring, `∀ a, a * a = a`)

DART records `PROP_000152` as having `MP_3` (subrings), `MP_4` (quotients), `MP_5`/`MP_6` (finite
and arbitrary products, the former via the generic `MP_5_of_MP_6` bridge), `MP_7`/`MP_8` (corner
`eRe` for any idempotent, `MP_8` via the generic `MP_8_of_MP_7` bridge), and `MP_9`
(localizations). Every one of these is close to definition-chasing: the identity `a * a = a`
transports along any subring inclusion, surjective ring hom (quotients, and cross-multiplication
for localizations), coordinatewise product, or Peirce corner. -/

@[dart_metaproperty]
theorem MP_3_P_152 : MP_3 P_152 := by
  dsimp [MP_3, P_152, RingProperty.left]
  intro R _ S h a
  exact Subtype.ext (h a)

@[dart_metaproperty]
theorem MP_4_P_152 : MP_4 P_152 := by
  dsimp [MP_4, P_152, RingProperty.left]
  intro R _ I _ h x
  obtain ⟨r, rfl⟩ := I.ringCon.mk'_surjective x
  change I.ringCon.mk' r * I.ringCon.mk' r = I.ringCon.mk' r
  rw [← map_mul, h r]

/-- **Arbitrary products.** Proved directly (no fullness/finiteness needed): idempotency of a
tuple is checked coordinatewise. -/
@[dart_metaproperty]
theorem MP_6_P_152 : MP_6 P_152 := by
  dsimp [MP_6, P_152, RingProperty.left]
  intro ι _ R _ h f
  funext i
  exact h i (f i)

@[dart_metaproperty]
theorem MP_5_P_152 : MP_5 P_152 := MP_5_of_MP_6 MP_6_P_152

/-- **The corner `eRe` for an arbitrary idempotent.** No fullness hypothesis is needed: every
element of `eRe` is already an element of `R`, hence idempotent by hypothesis; `Subtype.ext`
reduces the corner-ring equation to the ambient one. -/
@[dart_metaproperty]
theorem MP_7_P_152 : MP_7 P_152 := by
  dsimp [MP_7, P_152, RingProperty.left]
  intro R _ e idem h q
  exact Subtype.ext (h q.val)

@[dart_metaproperty]
theorem MP_8_P_152 : MP_8 P_152 := MP_8_of_MP_7 MP_7_P_152

/-- **Localizations.** Every element of `Localization S` is `mk r s` for `r : R`, `s : S`; since
`mk_mul` computes `mk r s * mk r s = mk (r * r) (s * s)`, and both `r * r = r` and (the
`Submonoid`-element equation) `s * s = s` hold by hypothesis, this is already `mk r s`. -/
@[dart_metaproperty]
theorem MP_9_P_152 : MP_9 P_152 := by
  dsimp [MP_9, P_152, RingProperty.left]
  intro R _ S _ h z
  induction z using Localization.induction_on with
  | _ y =>
    obtain ⟨r, s⟩ := y
    have hs : s * s = s := Subtype.ext (h s.val)
    change Localization.mk r s * Localization.mk r s = Localization.mk r s
    rw [Localization.mk_mul, h r, hs]

@[dart_metaproperty]
theorem MP_10_P_152 : MP_10 P_152 := MP_10_of_MP_3 MP_3_P_152

/-- **Booleanness is a local property.**  DART-unrecorded (`METAPROP_000011` has no record for
`PROP_000152`).

`a * a = a` is an elementwise vanishing statement (`a * a - a = 0`), and vanishing is checked
stalkwise: if every `R_𝔪` is Boolean then the image of `a * a - a` is `0` in every `R_𝔪`, so
`a * a - a = 0` by `eq_zero_of_localization_atPrime_maximal`
(`DartLean/Slop/Framework/LocalMetaProperty.lean`).

A pleasant sanity check on the direction of `MP_11`: the *converse* ascent statement is `MP_9`
(`MP_9_P_152` above), which is also true, so Booleanness is a genuinely `Spec`-local property in
both directions.  Note the trivial ring is Boolean, so the generic
`not_MP_11_of_fails_on_subsingleton` refutation does not apply here. -/
@[dart_metaproperty]
theorem MP_11_P_152 : MP_11 P_152 :=
  MP_11_of_maximal P_152 fun {R} _ H a => by
    have hz : a * a - a = 0 := by
      refine eq_zero_of_localization_atPrime_maximal ?_
      intro 𝔪 h𝔪
      have hb := @H 𝔪 h𝔪 (algebraMap R (Localization.AtPrime 𝔪) a)
      simp only [map_sub, map_mul]
      rw [hb]
      ring
    exact sub_eq_zero.mp hz

/-- **Booleanness passes to `I`-adic completions.**  DART-unrecorded (`METAPROP_000013` has no
record for `PROP_000152`).

`NCAdicCompletion I R` is a subring of the product `∏ₙ R ⧸ (Iⁿ • ⊤)`, and multiplication is
computed levelwise.  Each level is a quotient of `R`, hence Boolean, so idempotency is checked
levelwise via `NCAdicCompletion.ext`. -/
@[dart_metaproperty]
theorem MP_13_P_152 : MP_13 P_152 := by
  dsimp [MP_13, P_152, RingProperty.left]
  intro R _ I _ _ h x
  have hq : ∀ (J : Ideal R) [J.IsTwoSided] (b : R ⧸ J), b * b = b := by
    intro J _ b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, h r]
  exact NCAdicCompletion.ext fun n => hq _ (x.val n)


/-! ## `MP_15` (finitely generated algebras) is **FALSE** for `P_152` — derived by the closure

DART-unrecorded (`METAPROP_000015` has no record for `PROP_000152`).

**Rule I.** `MP_15` is *strictly stronger* than `MP_12` and `MP_4` restricted to commutative
rings: both `R[X]` and every quotient `R ⧸ I` are finite-type `R`-algebras (and `MP_15`, unlike
`MP_4`, has no properness hypothesis on `I`). So any **commutative** counterexample to either
metaproperty is automatically a counterexample to `MP_15`.  DART records `METAPROP_000012` (polynomial rings) **false** for
`PROP_000152`, with a commutative witness available.

**Witness: `k = 𝔽₂`, `A = 𝔽₂[X]`.**  `A` is a finite-type `𝔽₂`-algebra and `𝔽₂` is Boolean, but
`X² ≠ X` in `A`, so `P_152`'s predicate (`∀ a, IsIdempotentElem a`) fails.

Contrast `MP_13` (adic completions) and `MP_11` (locality), both of which **are** true for
`PROP_000152` — see `MP_13_P_152` and `MP_11_P_152` above.

Generic machinery: `DartLean/Slop/Framework/FiniteTypeMetaProperty.lean` (`not_MP_15_of_polynomial`,
`not_MP_15_of_quotient`, `not_MP_15_of_fails_on_subsingleton`). -/

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_152` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_152 : MP_16 P_152 := by
  refine ⟨{.all (.eqs {X 0 * X 0 - X 0})}, fun {R} _ _ ↦ ?_⟩
  simp [EquationSystem.Realize, Fin.snoc, P_152, IsIdempotentElem, sub_eq_zero]

end MP16

end DartLean
