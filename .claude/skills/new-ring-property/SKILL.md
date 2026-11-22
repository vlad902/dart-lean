---
name: new-ring-property
description: "Use when adding a new formalized DART ring property to this repo. Trigger on \"formalize/add (ring) property P_<n>\" or similar."
---

# New Ring Property

Scaffold a new `P_<n> : RingProperty` for DART's `PROP_<n>` at
`DartLean/Slop/RingProperties/P_<n>/Def.lean` (see below — **new
AI-generated work goes in `Slop`, not the top-level
`DartLean/RingProperties/`**), matching the pattern already established by
`P_1` and `P_8`.

## 0. Gather context first

- Get the DART id (`n`) and property name.
- Check **both** `DartLean/RingProperties/P_<n>/Def.lean` (reviewed) and
  `DartLean/Slop/RingProperties/P_<n>/Def.lean` (not yet reviewed) for whether this
  property already exists — the user manually moves files from the latter
  to the former as they're cleaned up, so either location is live.

## 1. Recall the `RingProperty` shape

From `DartLean/RingProperty.lean`:

```lean
structure RingProperty where
  toPred (R : Type u) [Ring R] : Prop
  well_defined {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S) (h : toPred R) : toPred S

structure SymmetricRingProperty extends RingProperty where
  symmetric {R : Type u} [Ring R] (h : toPred R) : toPred Rᵐᵒᵖ
```

Every `P_<n>` bundles the predicate with a proof that it transfers across a
ring isomorphism `φ : R ≃+* S`. **Before hunting for a transfer lemma from
scratch, look at how existing properties prove `well_defined`** (`rg -n well_defined
DartLean/RingProperties DartLean/Slop/RingProperties`): the ring/module/ideal/localization
transfer lemmas you need have usually been used already.

### `RingProperty` vs `SymmetricRingProperty` — decide this before writing `toPred`

`RingProperty` has **no** coercion to a function — you cannot write `P_<n>
R`. Every consumer must go through `P_<n>.left R` (`toPred R`) or `P_<n>.right
R` (`toPred Rᵐᵒᵖ`, the property applied to the opposite ring). This is
deliberate: a plain `RingProperty` is a Mathlib-default-handed (left)
predicate, and DART tracks `has_on_left`/`has_on_right` separately per ring
for exactly the properties where the two can differ, so nothing should be
able to silently apply the property without saying which side it means.

`SymmetricRingProperty` *does* coerce (`P_<n> R` works directly) because
`.left`/`.right` provably coincide for it (`SymmetricRingProperty.symmetric_iff`).
**Use `SymmetricRingProperty` whenever the property is genuinely two-sided**
— check this before writing `toPred`, not after:

- **DART `commutative_only` properties are always symmetric.** If `toPred`
  is wrapped `∃ h : IsMulCommutative R, ...` (or otherwise forces `R` to be
  commutative, e.g. via `IsField`, which bundles commutativity), build the
  ordinary `RingProperty` record (`toPred`/`well_defined`) *inline* as the
  argument to `SymmetricRingProperty.ofIsMulCommutative`, which transports
  `toPred R → toPred Rᵐᵒᵖ` generically along the canonical `R ≃+* Rᵐᵒᵖ`
  isomorphism Mathlib provides for commutative rings (`RingEquiv.toOpposite`)
  — no bespoke `symmetric` proof needed. One `def`, no intermediate name —
  see `DartLean/RingProperties/P_114/Def.lean` for the canonical
  worked example:

  ```lean
  def P_<n> : SymmetricRingProperty := .ofIsMulCommutative {
    toPred R := ∃ h : IsMulCommutative R, ...
    well_defined := ...
  } (fun h ↦ h.1)
  ```

  (Adjust `fun h ↦ h.1` to whatever extracts the `IsMulCommutative R`
  witness from `toPred R` — e.g. `fun h ↦ h.1.1` if the comm witness is
  nested deeper, `fun h ↦ ⟨⟨h.1⟩⟩` if `toPred` only has a raw `∀ a b, a * b
  = b * a` fact rather than an explicit `IsMulCommutative` witness (see
  `P_173`), or `fun h ↦ isMulCommutative_iff.mpr h.1.mul_comm` if `toPred`
  goes through `IsField` instead (see `P_58`/`P_60`/`P_61`). Don't
  write `private def P_<n>Pred : RingProperty where ...` as a separate
  declaration first — a `private` helper can't be referenced from the
  `public`/`@[expose]`d `def P_<n>` in this repo's module system, so it has
  to be inlined as shown.)

- **Other genuinely two-sided predicates** — the predicate doesn't
  privilege a side even for noncommutative `R` (e.g. `IsDomain`,
  `IsReduced`, `Finite`, `Countable`, `IsSimpleRing`, `IsSemisimpleRing`,
  `Nonempty (StarRing R)`, `Nonempty (R ≃+* Rᵐᵒᵖ)`, an idempotent-ring-style
  self-dual formula like `∀ a, a * a = a`) — write `SymmetricRingProperty`
  directly with a bespoke `symmetric` proof transporting the witness to
  `Rᵐᵒᵖ` by hand (or via `well_defined` composed with a known `R ≃+* Rᵐᵒᵖ`
  when one exists, e.g. `P_162`'s own predicate).

- Any `PROP_<n>` marked `symmetric: false` is a RingProperty, anything
  `symmetric: true` MUST be formalized as a SymmetricRingProperty. Leave
  the proof of symmetry sorry if necessary but match DART's entry.

### If DART's own `symmetric` field for this `PROP_<n>` is `true`, don't quietly punt to plain `RingProperty`

Check the `symmetric:` field in `dart_data/db/ringapp/property/PROP_<padded-n>/data.yaml` before deciding the shape. This field is DART's own record of whether *this
specific property* is mathematically left-right symmetric — it is not a hint about how easy the
Lean proof will be, and the two can come apart: a property can be genuinely two-sided (DART
`symmetric: true`) via a real theorem that isn't visible in the shape of your `toPred` formula and
isn't (yet) in Mathlib (e.g. stable range 1 is symmetric by a theorem of Vaserstein; strongly
π-regular by Dischinger; quasi-Frobenius by a classical Artinian/self-injective argument; the
left/right agreement of the Jacobson radical is itself a standalone classical fact). None of that
is "not symmetric in general" in the sense the previous bullet means — DART is asserting it *is*
symmetric, full stop, for every ring.

**When `symmetric: true`, always build a `SymmetricRingProperty`.** Two acceptable outcomes:

1. The `symmetric` proof closes (transport by hand, or via a `well_defined` composed with a known
   `R ≃+* Rᵐᵒᵖ`/order-iso, as in the bullet above). Ship it.
2. It doesn't close in budget. Write the `SymmetricRingProperty` anyway with
   `symmetric {R} _ h := by sorry` (no axiom, no faked proof, no silent downgrade to a plain
   `RingProperty` that only *mentions* the discrepancy in a docstring), and explain in the docstring
   what is missing. Leave off `@[dart_property]` until the `sorry` is gone: the attribute rejects
   it, and no theorem, ring fact or meta-property about `P_<n>` can be tagged until it is.

Only fall back to a genuinely plain `RingProperty` (no `SymmetricRingProperty` wrapper at all, no
sorry) when DART's own `symmetric` field for that `PROP_<n>` is `false` — that's the previous
bullet's territory, where asymmetry is the *correct* mathematical answer, not a shortcut.

## 2. Create `DartLean/Slop/RingProperties/P_<n>/Def.lean`

**Simple case** — the predicate already exists in Mathlib along with an
`_iff`/transfer lemma along ring isomorphisms (or one composes trivially).
Template, based on `DartLean/RingProperties/P_8/Def.lean`:

```lean
module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_<n> : RingProperty where
  toPred R := <Mathlib predicate, e.g. IsDomain R>
  well_defined φ h := <proof, e.g. φ.isDomain_iff.mp h>

end DartLean
```

Every `P_<n>` is tagged `@[dart_property]` (a `RingProperty` or `SymmetricRingProperty`
named `P_<n>`, sorry-free). Ring facts (`@[dart_ring_property]`), theorems
(`@[dart_ring_theorem]`) and meta-properties (`@[dart_metaproperty]`) about `P_<n>` are
rejected until it is.

**`ULift` invariance.** Below `P_<n>` in the same `Def.lean`, state and prove (see
`DartLean/RingProperties/P_8/Def.lean`):

```lean
universe v w

theorem P_<n>.ulift_iff : RingPropertyULifts.{v, w} P_<n> P_<n> := fun {R : Type v} [Ring R] =>
  <transfer along `(ULift.ringEquiv : ULift.{w} R ≃+* R)`>
```

`well_defined` only works within one universe, so the proof needs a cross-universe transfer.

**`commutative_only` DART properties** — if the predicate needs
`[CommRing R]` but DART's `commutative_only` flag says the property is only
ever asserted about commutative rings, don't require `[CommRing]` in
`toPred`'s signature (it must typecheck for the ambient `[Ring R]`).
Instead wrap commutativity existentially as `IsMulCommutative R` and build a
local `CommRing` instance from it via the scoped Mathlib instance
`IsMulCommutative.instCommRing` (`[Ring R] [IsMulCommutative R] : CommRing
R`, reusing the ambient `Ring R` data — see
`DartLean/RingProperties/P_111/Def.lean` for a worked example):

```lean
public import DartLean.RingProperties.P_1.Def -- MulEquiv.isMulCommutative_iff

def P_<n> : RingProperty where
  toPred R := ∃ h : IsMulCommutative R, letI : CommRing R := IsMulCommutative.instCommRing
    <predicate needing CommRing, e.g. IsDedekindDomain R>
  well_defined {R S} _ _ φ h := by
    obtain ⟨hcomm, hp⟩ := h
    have hcommS : IsMulCommutative S := MulEquiv.isMulCommutative_iff φ |>.mp hcomm
    refine ⟨hcommS, ?_⟩
    let : CommRing R := IsMulCommutative.instCommRing
    let : CommRing S := IsMulCommutative.instCommRing
    <transfer hp along φ>
```

`MulEquiv.isMulCommutative_iff` (the `IsMulCommutative` transfer lemma along
a `MulEquiv`) lives in `DartLean/RingProperties/P_1/Def.lean` — `public
import DartLean.RingProperties.P_1.Def` to reuse it. `IsMulCommutative.instCommRing`
itself is a *scoped* Mathlib instance (`Mathlib.Algebra.Ring.Defs`), so
referencing it by its full name works without an `open scoped` — no import
beyond ordinary Mathlib transitive imports is needed for it specifically. If
you need to build an `IsMulCommutative R` witness from a raw `∀ a b, a * b =
b * a` fact (e.g. one derived by hand rather than obtained from `P_1`), use
`⟨⟨hcomm⟩⟩`.

**Data-carrying classes** (the predicate class has function-valued fields,
e.g. `OreSet`'s `oreNum`/`oreDenom`, `EuclideanDomain`'s `quotient`, a
`star` involution) aren't directly `Prop`s. Wrap with `Nonempty (...)` (the
property is "such a structure *exists*") and, in `well_defined`, conjugate
every witnessing function by `φ`/`φ.symm` by hand — see
`DartLean/Slop/RingProperties/P_94/Def.lean` (`OreSet`),
`DartLean/RingProperties/P_113/Def.lean` (`EuclideanDomain`, also `commutative_only`), or
`DartLean/Slop/RingProperties/P_163/Def.lean` (`StarRing`) for worked examples of each.

**Case needing a local transfer lemma** — no ready-made `_iff` lemma exists
for the isomorphism-invariance direction you need, and no existing property
uses one either. You need to write it yourself. Only reach for this
after searching Mathlib (LeanSearch, Loogle, or `rg` over `.lake/packages/mathlib`).

## Left/right convention — this project formalizes left actions by default

DART states most one-sided ring properties "on the right" by default
("right Ore condition," "ACC on principal right ideals," "right Bezout
domain," "injective as a right module," etc.), while Mathlib's
ring-theory API conventionally defaults to the *left* action (e.g. `IsNoetherianRing R`
is about *left* ideals, since `Module R R` uses left scalar multiplication).

**Decision: don't chase DART's stated side.** For all properties, it is
*standard* to formalize it on the left in this repository.
This is a deliberate, settled choice, not an oversight to "fix" later.

## 3. Wire it into `DartLean.lean`

Add:

```lean
import DartLean.Slop.RingProperties.P_<n>.Def
```

## Meta-properties

Proofs and refutations of DART's meta-properties for `P_<n>` live in
`RingProperties/P_<n>/Meta.lean` (hand-written refutations that need witness rings in
`MetaRefutations.lean`). Each is tagged `@[dart_metaproperty]` and named for the cell, and the
attribute checks the name against the statement:

```lean
@[dart_metaproperty]
theorem MP_3_P_<n> : MP_3 P_<n> := by
  ...

@[dart_metaproperty]
theorem not_MP_1_P_<n>.{u} : ¬ MP_1.{u} P_<n> := ...
```

A proof must hold at every universe; a refutation may pick one. Put the whole proof under the
tagged name rather than wrapping a separate `..._witness` lemma.

## 4. Build

Build the files you changed with `lake build <Module.Name>` (e.g. `lake build DartLean.Slop.RingProperties.P_<n>.Def`) and resolve any errors before considering this done. No `sorry`s.

## 5. (Optional) Prove it for a specific ring

To show some `R_<m>` satisfies this property, see the `new-ring` skill's
step 4 (`DartLean/Slop/Rings/R_<m>/Properties.lean`, or its own `P_<n>.lean` if long).
