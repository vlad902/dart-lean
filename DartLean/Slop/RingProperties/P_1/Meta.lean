module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

namespace DartLean

/-! # Further metaproperties of `P_1` ("commutative")

`MP_11` (descent from the stalks), `MP_13` (`I`-adic completions) and `MP_15` (finitely generated
algebras) each conclude the property for a **commutative** ring, so a property enjoyed by *every*
commutative ring gets all three for free, with the hypothesis entirely unused.  For `PROP_000001`
the fact is a tautology: the property *is* commutativity. -/

section

universe u


/-! ### `MP_13` (`I`-adic completion) helpers over commutative rings

`MP_13` (`METAPROP_000013`) is stated for arbitrary rings and two-sided ideals,
```
∀ {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided], I ≠ ⊤ →
  P.left R → P.left (NCAdicCompletion I R)
```
(`DartLean/RingMetaProperty.lean`). `I ≠ ⊤` (matching `MP_4`'s "proper ideal" guard) rules out
the degenerate completion at `⊤`, the zero ring.

This file only holds helpers for the commutative case, where `NCAdicCompletion I R` is Mathlib's
`AdicCompletion I R` (`NCAdicCompletion.equivAdicCompletion`). A property enjoyed by every
commutative ring gets `MP_13` only if it also forces commutativity
(`MP_13_of_forall_isMulCommutative`); the general engines are in
`DartLean/Slop/NCAdicCompletion/Engines.lean`. -/

/-- Two elements of `AdicCompletion I R` agreeing at every level are equal — the completion is
(definitionally) a subring of `∀ n, R ⧸ (I ^ n • ⊤)` (`AdicCompletion.subring`), so equality is
checked levelwise. -/
theorem AdicCompletion.ext_val {R : Type u} [CommRing R] {I : Ideal R}
    {x y : AdicCompletion I R} (h : ∀ n, x.val n = y.val n) : x = y :=
  Subtype.ext (funext h)

/-- **`MP_13` for a property enjoyed by *every* commutative ring.**  `AdicCompletion I R` is a
commutative ring (`AdicCompletion.instCommRing`), so a property that all commutative rings have
passes to it with the hypotheses on `R`/`I` left completely unused.

The `MP_13` analogue of `MP_9_of_forall_isMulCommutative` and
`MP_11_of_forall_isMulCommutative`. -/
theorem MP_13_of_forall_isMulCommutative (P : RingProperty)
    (hc : ∀ {R : Type u} [Ring R], P.left R → IsMulCommutative R)
    (h : ∀ (R : Type u) [Ring R], IsMulCommutative R → P.toPred R) : MP_13 P := by
  intro R _ I _ _ hR
  have := hc hR
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact P.well_defined (NCAdicCompletion.equivAdicCompletion I).symm
    (h _ ⟨⟨fun a b ↦ mul_comm a b⟩⟩)


end


/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000001`).  `MP_11`'s conclusion is about a `CommRing`, so
the "all stalks" hypothesis is unused.  See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_1 : MP_11 P_1 := MP_11_of_forall_isMulCommutative P_1 (fun _ _ hc => hc)

/-- **`I`-adic completions.**  DART-unrecorded (`METAPROP_000013` has no record for `PROP_000001`).  `AdicCompletion I R` is a commutative ring.
See `DartLean.MP_13_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_13_P_1 : MP_13 P_1 :=
  MP_13_of_forall_isMulCommutative P_1 (fun h => h) (fun _ _ hc => hc)

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000001`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`.  See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_1 : MP_15 P_1 := MP_15_of_forall_isMulCommutative P_1 (fun _ _ hc => hc)

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000001`).  Exactly as cheap as polynomial rings (`MP_12`): the Cauchy product
`coeff n (f * g) = Σ_{i+j=n} f_i g_j` is symmetric in `f` and `g` once the coefficient ring is
commutative, which is what Mathlib's `PowerSeries.instCommRing` records. -/
@[dart_metaproperty]
theorem MP_14_P_1 : MP_14 P_1 := by
  dsimp [MP_14, P_1]
  intro R _ hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  infer_instance

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_1` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_1 : MP_16 P_1 := by
  refine ⟨{.all (.all (.eqs {X 0 * X 1 - X 1 * X 0}))}, fun {R} _ _ ↦ ?_⟩
  have key : P_1.left R ↔
      ∀ x y : R, x * y = y * x := by
    exact ⟨fun h ↦ h.is_comm.comm, fun h ↦ ⟨⟨h⟩⟩⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
